/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Quartet.MixedForms

/-!
# Conditional pair averages and exterior projections

Finite identities for the pair chart in Sections 16–18 of
the manuscript.
All vector norms in the quadratic forms are Euclidean, written using `dotProduct`.
-/

open scoped Matrix
open Paley.Spectral Paley.Quartet

public section

namespace Paley.Higher

section PairChart

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- Unit indicator of the remaining clique after deleting the mark `k`. -/
@[expose] noncomputable def condV (A : Finset K) (k : K) (x : squareSet K) : ℝ :=
  if x.val ∈ A.erase k then 1 / Real.sqrt (A.card - 1 : ℝ) else 0

/-- Compression of `projU` to neighbors of `k` in the pair chart, extended by zero. -/
@[expose] noncomputable def condX (k : K) : Matrix (squareSet K) (squareSet K) ℝ :=
  Matrix.of fun z x =>
    if projConfR K (some k) (some z.val) = 1 ∧ projConfR K (some k) (some x.val) = 1
    then projU K (some z.val) (some x.val) else 0

/-- Row sum over all marks in the pair chart. -/
@[expose] noncomputable def pairRowSum (A : Finset K) (z : squareSet K) : ℝ :=
  ∑ x ∈ A, projConfR K (some z.val) (some x)

private lemma condX_entry (hq : Fintype.card K % 4 = 1) {A : Finset K}
    (hs : ∀ x ∈ A, quadraticChar K x = 1)
    (hc : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → projConfR K (some x) (some y) = 1)
    (hm : 2 ≤ A.card) {k : K} (hk : k ∈ A) (z : squareSet K) :
    Real.sqrt (Fintype.card K * (A.card - 1 : ℝ)) * (condX k *ᵥ condV A k) z =
      (if projConfR K (some z.val) (some k) = 1 then (1 : ℝ) else 0) *
        (pairRowSum A z - 1) := by
  have hq' : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
  have hm' : (0 : ℝ) < A.card - 1 := by
    have : (2 : ℝ) ≤ A.card := by exact_mod_cast hm
    linarith
  let f (x : K) :=
    (if projConfR K (some k) (some z.val) = 1 ∧ projConfR K (some k) (some x) = 1
     then projU K (some z.val) (some x) else 0) *
    (if x ∈ A.erase k then 1 / Real.sqrt (A.card - 1 : ℝ) else 0)
  have hsub : A.erase k ⊆ squareSet K := by
    intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs x (Finset.mem_of_mem_erase hx)⟩
  have hsum : (condX k *ᵥ condV A k) z = ∑ x ∈ A.erase k, f x := by
    change (∑ x : squareSet K, f x.val) = _
    rw [← Finset.sum_subtype (squareSet K) (fun _ => Iff.rfl) f]
    exact (Finset.sum_subset hsub fun x _ hx => by simp only [f, ite_eq_right hx, mul_zero]).symm
  rw [hsum, Real.sqrt_mul hq'.le, Finset.mul_sum]
  have hzk := projConfR_symm hq (some k) (some z.val)
  by_cases h : projConfR K (some z.val) (some k) = 1
  · rw [ite_eq_left h, one_mul, pairRowSum, ← h, ← Finset.sum_erase_eq_sub hk]
    refine Finset.sum_congr rfl fun x hx => ?_
    obtain ⟨hne, hxA⟩ := Finset.mem_erase.mp hx
    simp only [f, hx, hzk, h, hc k hk x hxA hne.symm, and_self, ite_true, projU,
      Matrix.smul_apply, smul_eq_mul]
    field_simp
  · simp [f, hzk, h]

/-- The exact entry of the scaled conditional mean, on and off the clique (`lem:avg`). -/
theorem avg_cond_X_apply (hq : Fintype.card K % 4 = 1) (A : Finset K)
    (hs : ∀ x ∈ A, quadraticChar K x = 1)
    (hc : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → projConfR K (some x) (some y) = 1)
    (hm : 2 ≤ A.card) (z : squareSet K) :
    let m := (A.card : ℝ)
    let O := pairRowSum A z
    m * Real.sqrt (Fintype.card K * (m - 1)) *
        (m⁻¹ * ∑ k ∈ A, (condX k *ᵥ condV A k) z) =
      if z.val ∈ A then (m - 1) * (m - 2) else ((m + O) * (O - 1)) / 2 := by
  dsimp only
  have hm' : (A.card : ℝ) ≠ 0 := by exact_mod_cast (show A.card ≠ 0 by omega)
  rw [mul_right_comm, mul_inv_cancel_left₀ hm', mul_comm, Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun k hk => condX_entry hq hs hc hm hk z), ← Finset.sum_mul]
  split_ifs with hz
  · have hrow : pairRowSum A z = (A.card : ℝ) - 1 := by
      unfold pairRowSum
      rw [← Finset.sum_erase A (f := fun x => projConfR K (some z.val) (some x))
        (a := z.val) (projConfR_diag hq (some z.val))]
      rw [Finset.sum_congr rfl (show ∀ k ∈ A.erase z.val,
          projConfR K (some z.val) (some k) = 1 from fun k hk =>
        hc z.val hz k (Finset.mem_of_mem_erase hk) (Finset.ne_of_mem_erase hk).symm)]
      simp [Finset.card_erase_of_mem hz, Nat.cast_sub (Finset.card_pos.mpr ⟨_, hz⟩)]
    have hcount : (∑ k ∈ A, if projConfR K (some z.val) (some k) = 1
        then (1 : ℝ) else 0) = pairRowSum A z := by
      refine Finset.sum_congr rfl fun k hk => ?_
      by_cases he : z.val = k
      · simp [← he, projConfR_diag hq]
      · simp [hc z.val hz k hk he]
    rw [hcount, hrow]
    ring
  · have hcount : (∑ k ∈ A, if projConfR K (some z.val) (some k) = 1
        then (1 : ℝ) else 0) = ((A.card : ℝ) + pairRowSum A z) / 2 := by
      calc
        _ = ∑ k ∈ A, (1 + projConfR K (some z.val) (some k)) / 2 := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hne : some z.val ≠ some k := fun e => hz (Option.some.inj e ▸ hk)
          rcases sq_eq_one_iff.mp (projConfR_sq_eq_one_of_ne hq hne) with h | h <;>
            norm_num [h]
        _ = _ := by simp [← Finset.sum_div, Finset.sum_add_distrib, pairRowSum]
    rw [hcount]
    ring

/-- The exterior error and the centered clique vector have disjoint supports. -/
theorem pair_support_orthogonal (A : Finset K) (e bm : squareSet K → ℝ)
    (he : ∀ z : squareSet K, z.val ∈ A → e z = 0)
    (hb : ∀ z : squareSet K, z.val ∉ A → bm z = 0) : dotProduct e bm = 0 := by
  refine Finset.sum_eq_zero fun z _ => ?_
  by_cases hz : z.val ∈ A
  · rw [he z hz, zero_mul]
  · rw [hb z hz, mul_zero]

end PairChart

section Schur

private lemma schur_coordinate (a b d p r t x y u v : ℝ) (ha : 0 < a)
    (hδ : 0 < a * d - b ^ 2) (hp : (a * d - b ^ 2) * p = d)
    (hr : (a * d - b ^ 2) * r = -b) (ht : (a * d - b ^ 2) * t = a) :
    0 ≤ p * (x * x) + 2 * r * (x * y) + t * (y * y) + 2 * (x * u) +
      2 * (y * v) + a * (u * u) + d * (v * v) + 2 * b * (u * v) := by
  apply nonneg_of_mul_nonneg_right _ (mul_pos ha hδ)
  calc
    0 ≤ (a * d - b ^ 2) * (x + a * u + b * v) ^ 2 +
        (a * y - b * x + (a * d - b ^ 2) * v) ^ 2 :=
      add_nonneg (mul_nonneg hδ.le (sq_nonneg _)) (sq_nonneg _)
    _ = _ := by
      linear_combination -a * x ^ 2 * hp - 2 * a * x * y * hr - a * y ^ 2 * ht

/-- Completing the square for a positive definite pair of coefficients (`eq:pair`).
The omitted mixed term in the last quadratic form vanishes by orthogonality. -/
theorem pair_schur_ineq {α : Type*} [Fintype α] (M Minv : Matrix (Fin 2) (Fin 2) ℝ)
    (hs : M.IsSymm) (ha : 0 < M 0 0) (hd : 0 < M 0 0 * M 1 1 - M 0 1 ^ 2)
    (hi : M * Minv = 1) (u₁ u₂ b₁ b₂ : α → ℝ) (hb : dotProduct b₁ b₂ = 0) :
    0 ≤ Minv 0 0 * dotProduct u₁ u₁ + 2 * Minv 0 1 * dotProduct u₁ u₂ +
      Minv 1 1 * dotProduct u₂ u₂ + 2 * dotProduct u₁ b₁ + 2 * dotProduct u₂ b₂ +
      M 0 0 * dotProduct b₁ b₁ + M 1 1 * dotProduct b₂ b₂ := by
  have he : M 1 0 = M 0 1 := hs.apply 0 1
  have h (i j : Fin 2) := congrArg (fun N : Matrix (Fin 2) (Fin 2) ℝ => N i j) hi
  have h00 : M 0 0 * Minv 0 0 + M 0 1 * Minv 1 0 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, he] using h 0 0
  have h01 : M 0 0 * Minv 0 1 + M 0 1 * Minv 1 1 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, he] using h 0 1
  have h10 : M 0 1 * Minv 0 0 + M 1 1 * Minv 1 0 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, he] using h 1 0
  have h11 : M 0 1 * Minv 0 1 + M 1 1 * Minv 1 1 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, he] using h 1 1
  have hp : (M 0 0 * M 1 1 - M 0 1 ^ 2) * Minv 0 0 = M 1 1 := by
    linear_combination M 1 1 * h00 - M 0 1 * h10
  have hr : (M 0 0 * M 1 1 - M 0 1 ^ 2) * Minv 0 1 = -M 0 1 := by
    linear_combination M 1 1 * h01 - M 0 1 * h11
  have ht : (M 0 0 * M 1 1 - M 0 1 ^ 2) * Minv 1 1 = M 0 0 := by
    linear_combination M 0 0 * h11 - M 0 1 * h01
  have hsum := Finset.sum_nonneg (s := Finset.univ) fun i _ =>
    schur_coordinate _ _ _ _ _ _ (u₁ i) (u₂ i) (b₁ i) (b₂ i) ha hd hp hr ht
  unfold dotProduct at hb ⊢
  simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, hb, mul_zero, add_zero] using hsum

end Schur

/-- Off the diagonal the sum of the two kernels selects precisely positive entries. -/
theorem unsigned_plus_signed_pair_eq {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) (x z : squareSet K) (hne : x ≠ z) :
    (1 + projConfR K (some z.val) (some x.val)) *
        quartetV K none (some 0) (some z.val) (some x.val) / (4 * Real.sqrt (Fintype.card K)) =
      (1 / (2 * Real.sqrt (Fintype.card K))) *
        (if projConfR K (some z.val) (some x.val) = 1 then
          quartetV K none (some 0) (some z.val) (some x.val) else 0) := by
  have h : some z.val ≠ some x.val := fun e => hne.symm (Subtype.ext (Option.some.inj e))
  rcases sq_eq_one_iff.mp (projConfR_sq_eq_one_of_ne hq h) with he | he
  · rw [he, ite_eq_left rfl]
    ring
  · norm_num [he]

/-- Chebyshev reduction of the signed residual (`lem:residual`). -/
theorem residual_L_h_eq (L_T2 L_h W₀ ρ_T2X ρ_sT2 ρ_T2 ρ_s ρ_T3 ρ_X3 ρ_X ρ_C3 c H : ℝ)
    (hW : L_T2 + L_h = 2 * W₀) (hL : L_T2 = 2 * ρ_T2X - ρ_sT2 - c * ρ_T2)
    (hsT : ρ_sT2 = (ρ_T3 + ρ_s) / 2) (hT : ρ_T2 = c ^ 2 + H) (hs : ρ_s = c)
    (hTX : ρ_T2X = (4 * ρ_X3 - ρ_X) / 3)
    (hC : ρ_C3 = 16 * ρ_X3 - 7 * ρ_X - 3 * ρ_T3) (hX : ρ_X = c) :
    L_h = 2 * W₀ - ρ_C3 / 6 + c ^ 3 + c * H := by
  rw [← hW, hL, hsT, hT, hs, hTX, hC, hX]
  ring

/-- The row factor in the exchange of anchors (`lem:exchange`). -/
theorem indicator_eq_half_sum (a b' d : ℝ) (ha : a ^ 2 = 1) (hb : b' ^ 2 = 1) :
    (if a = b' then (1 : ℝ) else 0) * a * d = (1 / 2 : ℝ) * (a + b') * d := by
  rcases sq_eq_one_iff.mp ha with rfl | rfl <;>
    rcases sq_eq_one_iff.mp hb with rfl | rfl <;> norm_num

/-- On the padded chart the compression of `UDUDU` is the cubic Chebyshev polynomial. -/
theorem padded_pair_T3_eq {α : Type*} [Fintype α] [DecidableEq α] (U Q : Matrix α α ℝ)
    (hU : U * U = 1) (hQ : Q * Q = Q) :
    let S := Q * U * Q
    let D := (2 : ℝ) • Q - 1
    Q * U * D * U * D * U * Q = (4 : ℝ) • (S * S * S) - (3 : ℝ) • S := by
  have hu (B : Matrix α α ℝ) : U * (U * B) = B := by rw [← mul_assoc, hU, one_mul]
  have hq (B : Matrix α α ℝ) : Q * (Q * B) = Q * B := by rw [← mul_assoc, hQ]
  dsimp only
  simp only [mul_sub, sub_mul, Matrix.smul_mul, Matrix.mul_smul, mul_one,
    mul_assoc, hu, hq, hQ]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

section Exterior

variable {ι α κ : Type*} [Fintype ι] [Fintype α] [DecidableEq α]

/-- The two exterior row projections, with `ε = 1` selecting equal signs. -/
@[expose] noncomputable def exteriorQ (s : ι → α → ℝ) (ε : ℝ) (i j : ι) (z : α) : ℝ :=
  (1 + ε * s i z * s j z) / 2

/-- Mean of the Gram matrices. -/
@[expose] noncomputable def exteriorA (Y : ι → Matrix α κ ℝ) : Matrix κ κ ℝ :=
  (1 / (Fintype.card ι : ℝ)) • ∑ i, (Y i)ᵀ * Y i

/-- Gram matrix of the mean. -/
@[expose] noncomputable def exteriorD (Y : ι → Matrix α κ ℝ) : Matrix κ κ ℝ :=
  let B := (1 / (Fintype.card ι : ℝ)) • ∑ i, Y i
  Bᵀ * B

/-- Gram matrix of the signed mean. -/
@[expose] noncomputable def exteriorL (Y : ι → Matrix α κ ℝ) (s : ι → α → ℝ) :
    Matrix κ κ ℝ :=
  let B := (1 / (Fintype.card ι : ℝ)) • ∑ i, Matrix.diagonal (s i) * Y i
  Bᵀ * B

/-- Mean Gram form weighted by the sign at the mark times the mean sign. -/
@[expose] noncomputable def exteriorT (Y : ι → Matrix α κ ℝ) (s : ι → α → ℝ) :
    Matrix κ κ ℝ :=
  let r := 1 / (Fintype.card ι : ℝ)
  r • ∑ i, (Y i)ᵀ * Matrix.diagonal (s i) * Matrix.diagonal (r • ∑ j, s j) * Y i

private lemma exterior_row (s x y : ι → ℝ) (hs : ∀ i, s i ^ 2 = 1)
    (a b : ℝ) (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) :
    let r := 1 / (Fintype.card ι : ℝ)
    let q := fun i j => (1 + a * s i * s j) / 2
    (1 / (Fintype.card ι : ℝ) ^ 2) * (∑ i, ∑ j,
        q i j * (x i + b * x j) * (q i j * (y i + b * y j))) =
      r * (∑ i, x i * y i) + b * ((r * ∑ i, x i) * (r * ∑ i, y i)) +
        a * (r * ∑ i, x i * s i * (r * ∑ j, s j) * y i) +
        a * b * ((r * ∑ i, s i * x i) * (r * ∑ i, s i * y i)) := by
  intro r q
  -- The two orders of the marks contribute the same double sum.
  let F (i j : ι) := x i * y i + b * x i * y j + a * (x i * s i * y i) * s j +
    a * b * (s i * x i) * (s j * y j)
  have hpair (i j : ι) :
      q i j * (x i + b * x j) * (q i j * (y i + b * y j)) = (F i j + F j i) / 2 := by
    have hsign : (a * s i * s j) ^ 2 = 1 := by rw [mul_pow, mul_pow, ha, hs, hs, one_mul, one_mul]
    have hq : q i j * q i j = q i j := by
      dsimp [q]
      linear_combination hsign / 4
    rw [mul_mul_mul_comm, hq]
    dsimp [q, F]
    linear_combination (1 + a * s i * s j) * x j * y j / 2 * hb
  have hsum : (∑ i, ∑ j, F i j) =
      (Fintype.card ι : ℝ) * (∑ i, x i * y i) + b * (∑ i, x i) * (∑ j, y j) +
      a * (∑ i, x i * s i * y i) * (∑ j, s j) +
      a * b * (∑ i, s i * x i) * (∑ j, s j * y j) := by
    simp only [F, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum, ← Finset.sum_mul]
  have hT : (∑ i, x i * s i * (r * ∑ j, s j) * y i) =
      (∑ i, x i * s i * y i) * (r * ∑ j, s j) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => mul_right_comm _ _ _
  simp only [hpair, ← Finset.sum_div, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => F j i), hsum, hT]
  dsimp [r]
  by_cases hm : (Fintype.card ι : ℝ) = 0
  · simp [hm]
  · field_simp
    ring

/-- All four exterior Gram identities for independent, uniformly sampled marks (`lem:four`). -/
theorem four_exterior_projections_eq (Y : ι → Matrix α κ ℝ) (s : ι → α → ℝ)
    (hs : ∀ i z, s i z ^ 2 = 1) (ε₁ ε₂ : ℝ) (h₁ : ε₁ ^ 2 = 1) (h₂ : ε₂ ^ 2 = 1) :
    let B := fun i j => Matrix.diagonal (exteriorQ s ε₁ i j) * (Y i + ε₂ • Y j)
    (1 / (Fintype.card ι : ℝ) ^ 2) • (∑ i, ∑ j, (B i j)ᵀ * B i j) =
      exteriorA Y + ε₂ • exteriorD Y + ε₁ • exteriorT Y s + (ε₁ * ε₂) • exteriorL Y s := by
  intro B
  ext k l
  have h (z : α) := exterior_row (fun i => s i z) (fun i => Y i z k) (fun i => Y i z l)
    (fun i => hs i z) ε₁ ε₂ h₁ h₂
  have he := Finset.sum_congr (s₁ := Finset.univ) rfl fun z _ => h z
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at he
  simp only [B, exteriorA, exteriorD, exteriorT, exteriorL, Matrix.add_apply,
    Matrix.smul_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply,
    ↓Matrix.diagonal_mul, ↓Matrix.mul_diagonal, exteriorQ, Pi.smul_apply, Finset.sum_apply,
    smul_eq_mul]
  have swap (f : ι → α → ℝ) : (∑ i, ∑ z, f i z) = ∑ z, ∑ i, f i z := Finset.sum_comm
  simp only [swap]
  exact he

/-- Each exterior form is positive semidefinite since it is a mean of Gram matrices. -/
theorem four_exterior_projections_psd [Fintype κ] (Y : ι → Matrix α κ ℝ) (s : ι → α → ℝ)
    (hs : ∀ i z, s i z ^ 2 = 1) (ε₁ ε₂ : ℝ) (h₁ : ε₁ ^ 2 = 1) (h₂ : ε₂ ^ 2 = 1)
    (v : κ → ℝ) :
    0 ≤ dotProduct v ((exteriorA Y + ε₂ • exteriorD Y + ε₁ • exteriorT Y s +
      (ε₁ * ε₂) • exteriorL Y s) *ᵥ v) := by
  rw [← four_exterior_projections_eq Y s hs ε₁ ε₂ h₁ h₂, Matrix.smul_mulVec,
    dotProduct_smul, smul_eq_mul]
  refine mul_nonneg (by positivity) ?_
  simp only [Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.transpose_transpose]
  exact Paley.Quartet.dotProduct_self_nonneg _

end Exterior

section WeightedExchange

variable {α : Type*} [DecidableEq α]

private lemma sum_exchange_erase (A : Finset α) (f : α → α → ℝ) :
    (∑ k ∈ A, ∑ x ∈ A.erase k, f k x) = ∑ k ∈ A, ∑ x ∈ A.erase k, f x k := by
  have hoff (g : α → α → ℝ) :
      (∑ k ∈ A, ∑ x ∈ A.erase k, g k x) =
        (∑ k ∈ A, ∑ x ∈ A, g k x) - ∑ k ∈ A, g k k := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k hk => Finset.sum_erase_eq_sub hk
  rw [hoff, hoff (fun k x => f x k), Finset.sum_comm]

/-- Exchange the third mark and the input in the positive class (`lem:cross`). -/
theorem weighted_exterior_exchange_pos (A : Finset α) (O : ℝ) (d V : α → ℝ)
    (g : α → α → ℝ) (hg : ∀ k x, g k x = g x k) :
    (∑ k ∈ A, ∑ x ∈ A.erase k, O * (1 + d k) * V k * d x * g k x) =
      ∑ k ∈ A, ∑ x ∈ A.erase k, O * d k * (1 + d x) * V x * g k x := by
  rw [sum_exchange_erase A (fun k x => O * (1 + d k) * V k * d x * g k x)]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun x _ => ?_
  rw [hg x k]
  ring

/-- Exchange the third mark and the input in the negative class (`lem:cross`). -/
theorem weighted_exterior_exchange_neg (A : Finset α) (O : ℝ) (d V : α → ℝ)
    (g : α → α → ℝ) (hg : ∀ k x, g k x = g x k) :
    (∑ k ∈ A, ∑ x ∈ A.erase k, O * (d k - 1) * V k * d x * g k x) =
      ∑ k ∈ A, ∑ x ∈ A.erase k, O * d k * (d x - 1) * V x * g k x := by
  rw [sum_exchange_erase A (fun k x => O * (d k - 1) * V k * d x * g k x)]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun x _ => ?_
  rw [hg x k]
  ring

end WeightedExchange

end Paley.Higher
