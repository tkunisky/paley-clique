/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Paley.Basic.ConferenceMatrix
public import Paley.Spectral.OutlierBound
public import Paley.Spectral.ProjectiveChart

/-!
# Quartet Operators, Equation `(eq:bzero)`, and Fourth-Moment Identity (`lem:mu`)

Implements Section 7 foundational algebra from the manuscript :
- `quartetV`, `vertexV`, `opV`, `opB0`, `opB1`, `opBb`: the four-point Frobenius trace `V_{ijkl}`,
 diagonal vertex operator `V`, pair operators `B_0`, `B_1`, and `B_b = (1 - b) B_0 + b B_1`.
- `quartetV_switching`: projective switching covariance of `V_{ijkl}` under `PGL₂(K)`.
- `localX_sq_eq_bzero` (`eq:bzero`): `X² = ((N - 1)/q) I + B_0 - (3 / (2 q)) (J - I)`.
- `sum_orderedQuadruples_signs`: Newton's fourth-power identity for `±1` signs:
 `∑_{distinct} s_{x₁} s_{x₂} s_{x₃} s_{x₄} = g⁴ - (6 n - 8) g² + 3 n (n - 2)`.
- `quartetV_clique_fourth_moment` (`lem:mu` Part 1): exact finite-`q` identity relating the
 clique mean of `V_{ijkl}` to the exterior fourth moment `∑_{z ∉ S} g_z⁴`.
- `tau_cliqueFrame_mul_opBb_eq` (`lem:mu` Part 2): exact finite-`q` identity
 `τ(F B_b) = (3 (n - 4) / (4 √q)) * μ_S`.
-/

open scoped Matrix MatrixGroups

public section

namespace Paley.Quartet

section Definitions

variable (K : Type*) [Field K] [Fintype K] [DecidableEq K]

/-- Four-point normalized sum `V_{ijkl} = q^{-1/2} ∑_z C_{iz} C_{jz} C_{kz} C_{lz}`. -/
@[expose] noncomputable def quartetV (i j k l : Option K) : ℝ :=
  (1 / Real.sqrt (Fintype.card K : ℝ)) *
    ∑ z : Option K,
      Spectral.projConfR K i z * Spectral.projConfR K j z *
      Spectral.projConfR K k z * Spectral.projConfR K l z

/-- Vertex function `V(x) = V_{∞, 0, 1, x}` on `D = localSet K`. -/
@[expose] noncomputable def vertexV (x : Spectral.localSet K) : ℝ :=
  quartetV K none (some 0) (some 1) (some x.val)

/-- Diagonal multiplication operator `V` on `D = localSet K`. -/
@[expose] noncomputable def opV : Matrix (Spectral.localSet K) (Spectral.localSet K) ℝ :=
  Matrix.diagonal (vertexV K)

/-- Unsigned pair operator `B_0(x, y) = (1 / (4 √q)) ∑_{{i,j} ⊂ {∞,0,1}} V_{ijxy}` (`x ≠ y`). -/
@[expose] noncomputable def opB0 : Matrix (Spectral.localSet K) (Spectral.localSet K) ℝ :=
  Matrix.of fun x y =>
    if x = y then 0
    else (1 / (4 * Real.sqrt (Fintype.card K : ℝ))) *
      (quartetV K none (some 0) (some x.val) (some y.val) +
       quartetV K none (some 1) (some x.val) (some y.val) +
       quartetV K (some 0) (some 1) (some x.val) (some y.val))

/-- Signed pair operator `B_1(x, y) = C_{xy} B_0(x, y)`. -/
@[expose] noncomputable def opB1 : Matrix (Spectral.localSet K) (Spectral.localSet K) ℝ :=
  Matrix.of fun x y => Spectral.projConfR K (some x.val) (some y.val) * opB0 K x y

/-- Interpolated pair operator `B_b = (1 - b) B_0 + b B_1`. -/
@[expose] noncomputable def opBb (b : ℝ) : Matrix (Spectral.localSet K) (Spectral.localSet K) ℝ :=
  (1 - b) • opB0 K + b • opB1 K

/-- Ordered distinct quadruples in a finite set `S`. -/
@[expose] def orderedQuadruples {α : Type*} [DecidableEq α] (S : Finset α) :
    Finset (α × α × α × α) :=
  (S ×ˢ S ×ˢ S ×ˢ S).filter fun q =>
    q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2.1 ∧ q.1 ≠ q.2.2.2 ∧
    q.2.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.2 ∧ q.2.2.1 ≠ q.2.2.2

end Definitions

section Identities

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

lemma quartetV_switching (hq : Fintype.card K % 4 = 1) (G : GL (Fin 2) K) (i j k l : Option K) :
    let g : PGL(Fin 2, K) := Matrix.ProjGenLinGroup.mk G
    quartetV K (Spectral.pgl2Act g i) (Spectral.pgl2Act g j)
        (Spectral.pgl2Act g k) (Spectral.pgl2Act g l) =
      (quadraticChar K (Spectral.switchScale G i : K) : ℝ) *
      (quadraticChar K (Spectral.switchScale G j : K) : ℝ) *
      (quadraticChar K (Spectral.switchScale G k : K) : ℝ) *
      (quadraticChar K (Spectral.switchScale G l : K) : ℝ) *
      quartetV K i j k l := by
  intro g
  simp only [quartetV]
  rw [← Fintype.sum_equiv (Equiv.ofBijective (Spectral.pgl2Act g) (Spectral.pgl2Act_bijective g))]
  swap
  · intro z
    exact (Spectral.projConfR K (Spectral.pgl2Act g i) (Spectral.pgl2Act g z) *
      Spectral.projConfR K (Spectral.pgl2Act g j) (Spectral.pgl2Act g z) *
      Spectral.projConfR K (Spectral.pgl2Act g k) (Spectral.pgl2Act g z) *
      Spectral.projConfR K (Spectral.pgl2Act g l) (Spectral.pgl2Act g z))
  · have hdet : (quadraticChar K (G : Matrix (Fin 2) (Fin 2) K).det : ℝ) ^ 2 = 1 := by
      have hne : (G : Matrix (Fin 2) (Fin 2) K).det ≠ 0 := by
        simpa using G.det.ne_zero
      exact_mod_cast quadraticChar_sq_one hne
    have hdet4 : (quadraticChar K (G : Matrix (Fin 2) (Fin 2) K).det : ℝ) ^ 4 = 1 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hdet, one_pow]
    have hterm : ∀ z : Option K,
        Spectral.projConfR K (Spectral.pgl2Act g i) (Spectral.pgl2Act g z) *
        Spectral.projConfR K (Spectral.pgl2Act g j) (Spectral.pgl2Act g z) *
        Spectral.projConfR K (Spectral.pgl2Act g k) (Spectral.pgl2Act g z) *
        Spectral.projConfR K (Spectral.pgl2Act g l) (Spectral.pgl2Act g z) =
        ((quadraticChar K (Spectral.switchScale G i : K) : ℝ) *
         (quadraticChar K (Spectral.switchScale G j : K) : ℝ) *
         (quadraticChar K (Spectral.switchScale G k : K) : ℝ) *
         (quadraticChar K (Spectral.switchScale G l : K) : ℝ)) *
        (Spectral.projConfR K i z * Spectral.projConfR K j z *
         Spectral.projConfR K k z * Spectral.projConfR K l z) := fun z => by
      have hsw := fun u => Spectral.projConfR_switching hq G u z
      rw [hsw i, hsw j, hsw k, hsw l]
      have hsq : (quadraticChar K (Spectral.switchScale G z : K) : ℝ) ^ 2 = 1 := by
        exact_mod_cast quadraticChar_sq_one (Spectral.switchScale G z).ne_zero
      have h4 : (quadraticChar K (Spectral.switchScale G z : K) : ℝ) ^ 4 = 1 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq, one_pow]
      calc _ = (quadraticChar K (G : Matrix (Fin 2) (Fin 2) K).det : ℝ) ^ 4 *
              (quadraticChar K (Spectral.switchScale G z : K) : ℝ) ^ 4 *
              ((quadraticChar K (Spectral.switchScale G i : K) : ℝ) *
               (quadraticChar K (Spectral.switchScale G j : K) : ℝ) *
               (quadraticChar K (Spectral.switchScale G k : K) : ℝ) *
               (quadraticChar K (Spectral.switchScale G l : K) : ℝ)) *
              (Spectral.projConfR K i z * Spectral.projConfR K j z *
               Spectral.projConfR K k z * Spectral.projConfR K l z) := by ring
        _ = _ := by rw [hdet4, h4, one_mul, one_mul]
    rw [Finset.sum_congr rfl fun z _ => hterm z, ← Finset.mul_sum]; ring
  · intro z; rfl

lemma opB0_isSymm (_hq : Fintype.card K % 4 = 1) : (opB0 K).IsSymm := by
  ext x y
  simp only [Matrix.transpose_apply, opB0, Matrix.of_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · have hyx : y ≠ x := Ne.symm hxy
    have hswap : ∀ u v : Option K,
        quartetV K u v (some y.val) (some x.val) = quartetV K u v (some x.val) (some y.val) := by
      intro u v
      simp only [quartetV]
      congr 1
      exact Finset.sum_congr rfl fun z _ => by ring
    simp only [hxy, hyx, ↓reduceIte, hswap]

lemma opB1_isSymm (hq : Fintype.card K % 4 = 1) : (opB1 K).IsSymm := by
  ext x y
  simp only [Matrix.transpose_apply, opB1, Matrix.of_apply, Spectral.projConfR_symm hq,
    (opB0_isSymm hq).apply]

/-- Equation `(eq:bzero)` :
`X² = ((N - 1)/q) I + B_0 - (3 / (2 q)) (J - I)`. -/
theorem localX_sq_eq_bzero (hq : Fintype.card K % 4 = 1) :
    Spectral.localX K * Spectral.localX K =
      ((((Spectral.localSet K).card : ℝ) - 1) / (Fintype.card K : ℝ)) • 1 +
        opB0 K -
        (3 / (2 * (Fintype.card K : ℝ))) •
          (Matrix.of (fun (_ _ : Spectral.localSet K) => (1 : ℝ)) - 1) := by
  set q : ℕ := Fintype.card K
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast Fintype.card_pos (α := K)
  ext x y
  simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.of_apply, Spectral.localX, Spectral.projU, opB0, smul_eq_mul]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte, mul_one, add_zero, sub_self, mul_zero, sub_zero]
    calc ∑ z : Spectral.localSet K,
            (1 / Real.sqrt (q : ℝ) * Spectral.projConfR K (some x.val) (some z.val)) *
            (1 / Real.sqrt (q : ℝ) * Spectral.projConfR K (some z.val) (some x.val))
        = (1 / (q : ℝ)) *
            ∑ z : Spectral.localSet K, Spectral.projConfR K (some x.val) (some z.val) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Spectral.projConfR_symm hq (some z.val) (some x.val)]
          have hsq : (1 / Real.sqrt (q : ℝ)) * (1 / Real.sqrt (q : ℝ)) = 1 / (q : ℝ) := by
            rw [one_div_mul_one_div, Real.mul_self_sqrt hq_pos.le]
          calc _ = ((1 / Real.sqrt (q : ℝ)) * (1 / Real.sqrt (q : ℝ))) *
                  Spectral.projConfR K (some x.val) (some z.val) ^ 2 := by ring
            _ = _ := by rw [hsq]
      _ = (1 / (q : ℝ)) * (((Spectral.localSet K).card : ℝ) - 1) := by
          congr 1
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x),
            Spectral.projConfR_diag hq, zero_pow (by norm_num), zero_add]
          have h1 : ∀ z ∈ Finset.univ.erase x,
              Spectral.projConfR K (some x.val) (some z.val) ^ 2 = 1 := fun z hz =>
            Spectral.projConfR_sq_eq_one_of_ne hq (fun h =>
              (Finset.ne_of_mem_erase hz) (Subtype.ext (Option.some_injective _ h).symm))
          rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one,
            Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_coe,
            Nat.cast_sub (Finset.card_pos.mpr ⟨x.val, x.property⟩), Nat.cast_one]
      _ = _ := by ring
  · simp only [hxy, ↓reduceIte, mul_zero, zero_add, sub_zero, mul_one]
    -- Expand `1_{z ∈ D}` on `Option K` via `(1 + C(∞,z)C(0,z) + C(∞,z)C(1,z) + C(0,z)C(1,z)) / 4`.
    have hmask : ∀ z : Option K,
        (if ∃ w : Spectral.localSet K, z = some w.val then (1 : ℝ) else 0) =
          (1 + Spectral.projConfR K none z * Spectral.projConfR K (some 0) z +
               Spectral.projConfR K none z * Spectral.projConfR K (some 1) z +
               Spectral.projConfR K (some 0) z * Spectral.projConfR K (some 1) z) / 4 -
          (if z = none ∨ z = some 0 ∨ z = some 1 then (1 / 2 : ℝ) else 0) := by
      intro z
      cases z with
      | none =>
        have h0 : Spectral.projConfR K none none = 0 := Spectral.projConfR_diag hq none
        have h1 : Spectral.projConfR K (some 0) none = 1 := Spectral.projConfR_some_none hq 0
        have h2 : Spectral.projConfR K (some 1) none = 1 := Spectral.projConfR_some_none hq 1
        simp [h0, h1, h2]; norm_num
      | some w =>
        by_cases hw0 : w = 0
        · subst hw0
          have hnot : (0 : K) ∉ Spectral.localSet K := by
            intro h0
            have hu0 := (Finset.mem_filter.mp h0).2.1
            simp at hu0
          have hC00 : Spectral.projConfR K (some 0) (some 0) = 0 := Spectral.projConfR_diag hq _
          have hCn0 : Spectral.projConfR K none (some 0) = 1 := Spectral.projConfR_none_some hq 0
          have hC10 : Spectral.projConfR K (some 1) (some 0) = 1 := by
            rw [Spectral.projConfR_some_some hq, sub_zero, map_one]; norm_num
          simp [hnot, hC00, hCn0, hC10]; norm_num
        · by_cases hw1 : w = 1
          · subst hw1
            have hnot : (1 : K) ∉ Spectral.localSet K := by
              intro h1
              have hu1 := (Finset.mem_filter.mp h1).2.2
              simp at hu1
            have hC11 : Spectral.projConfR K (some 1) (some 1) = 0 := Spectral.projConfR_diag hq _
            have hCn1 : Spectral.projConfR K none (some 1) = 1 := Spectral.projConfR_none_some hq 1
            have hC01 : Spectral.projConfR K (some 0) (some 1) = 1 := by
              rw [Spectral.projConfR_symm hq, Spectral.projConfR_some_some hq, sub_zero,
                map_one]; norm_num
            simp [hnot, hC11, hCn1, hC01]; norm_num
          · have hiff : (∃ u : Spectral.localSet K, some w = some u.val) ↔
                quadraticChar K w = 1 ∧ quadraticChar K (w - 1) = 1 := by
              constructor
              · rintro ⟨⟨u, hu⟩, h⟩; rw [Option.some_injective _ h]
                exact (Finset.mem_filter.mp hu).2
              · rintro ⟨h1, h2⟩
                exact ⟨⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩⟩, rfl⟩
            have hχ0 : quadraticChar K w = 1 ∨ quadraticChar K w = -1 := by
              rcases sq_eq_one_iff.mp (quadraticChar_sq_one hw0) with h | h <;> simp [h]
            have hχ1 : quadraticChar K (w - 1) = 1 ∨ quadraticChar K (w - 1) = -1 := by
              rcases sq_eq_one_iff.mp (quadraticChar_sq_one (sub_ne_zero.mpr hw1)) with h | h <;>
                simp [h]
            have hCnw : Spectral.projConfR K none (some w) = 1 := Spectral.projConfR_none_some hq w
            have hC0w : Spectral.projConfR K (some 0) (some w) = (quadraticChar K w : ℝ) := by
              rw [Spectral.projConfR_symm hq, Spectral.projConfR_some_some hq, sub_zero]
            have hC1w : Spectral.projConfR K (some 1) (some w) =
                (quadraticChar K (w - 1) : ℝ) := by
              rw [Spectral.projConfR_symm hq, Spectral.projConfR_some_some hq]
            rw [if_congr hiff rfl rfl]
            simp only [hCnw, hC0w, hC1w, hw0, hw1, reduceCtorEq, Option.some.injEq, or_self,
              ↓reduceIte, sub_zero]
            rcases hχ0 with h0 | h0 <;> rcases hχ1 with h1 | h1 <;> simp [h0, h1]
            norm_num
    have hsumD : ∑ z : Spectral.localSet K,
          Spectral.projConfR K (some x.val) (some z.val) *
          Spectral.projConfR K (some y.val) (some z.val) =
        ∑ z : Option K,
          (if ∃ w : Spectral.localSet K, z = some w.val then (1 : ℝ) else 0) *
          (Spectral.projConfR K (some x.val) z * Spectral.projConfR K (some y.val) z) := by
      have h1 : ∀ z : Option K,
          (if ∃ w : Spectral.localSet K, z = some w.val then (1 : ℝ) else 0) *
            (Spectral.projConfR K (some x.val) z * Spectral.projConfR K (some y.val) z) =
          if ∃ w : Spectral.localSet K, z = some w.val then
            Spectral.projConfR K (some x.val) z * Spectral.projConfR K (some y.val) z else 0 :=
        fun z => by split_ifs <;> simp
      simp_rw [h1, ← Finset.sum_filter]
      refine Finset.sum_bij (fun (w : Spectral.localSet K) _ => some w.val)
        (fun w _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨w, rfl⟩⟩)
        (fun w₁ _ w₂ _ h => Subtype.ext (Option.some_injective _ h))
        (fun z hz => by
          rcases (Finset.mem_filter.mp hz).2 with ⟨w, rfl⟩
          exact ⟨w, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    have horth : ∑ z : Option K,
        Spectral.projConfR K (some x.val) z * Spectral.projConfR K (some y.val) z = 0 := by
      have hmul := congrArg (fun M : Matrix (Option K) (Option K) ℝ => M (some x.val) (some y.val))
        (Spectral.projConfR_mul_self hq)
      have hne : (some x.val : Option K) ≠ some y.val :=
        fun h => hxy (Subtype.ext (Option.some_injective _ h))
      simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, hne, ↓reduceIte,
        smul_zero] at hmul
      refine (Finset.sum_congr rfl fun z _ => ?_).trans hmul
      rw [Spectral.projConfR_symm hq z (some y.val)]
    have hmarks : ∑ z : Option K,
        (if z = none ∨ z = some 0 ∨ z = some 1 then (1 / 2 : ℝ) else 0) *
          (Spectral.projConfR K (some x.val) z * Spectral.projConfR K (some y.val) z) =
        3 / 2 := by
      have hsub : (Finset.univ.filter fun z : Option K => z = none ∨ z = some 0 ∨ z = some 1) =
          {none, some 0, some 1} := by ext z; simp
      have hrew : ∀ z : Option K,
          (if z = none ∨ z = some 0 ∨ z = some 1 then (1 / 2 : ℝ) else 0) *
            (Spectral.projConfR K (some x.val) z * Spectral.projConfR K (some y.val) z) =
          if z = none ∨ z = some 0 ∨ z = some 1 then
            (1 / 2 : ℝ) * (Spectral.projConfR K (some x.val) z *
              Spectral.projConfR K (some y.val) z)
          else 0 := fun z => by split_ifs <;> simp
      simp_rw [hrew, ← Finset.sum_filter, hsub]
      rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp [zero_ne_one]),
        Finset.sum_singleton]
      have hC : ∀ u : Spectral.localSet K,
          Spectral.projConfR K (some u.val) none = 1 ∧
          Spectral.projConfR K (some u.val) (some 0) = 1 ∧
          Spectral.projConfR K (some u.val) (some 1) = 1 := fun u => by
        have hu := (Finset.mem_filter.mp u.property).2
        refine ⟨Spectral.projConfR_some_none hq u.val, ?_, ?_⟩
        · rw [Spectral.projConfR_some_some hq, sub_zero, hu.1]; norm_num
        · rw [Spectral.projConfR_some_some hq, hu.2]; norm_num
      rw [(hC x).1, (hC y).1, (hC x).2.1, (hC y).2.1, (hC x).2.2, (hC y).2.2]; norm_num
    have hLHS : ∑ z : Spectral.localSet K,
          (1 / Real.sqrt (q : ℝ) * Spectral.projConfR K (some x.val) (some z.val)) *
          (1 / Real.sqrt (q : ℝ) * Spectral.projConfR K (some z.val) (some y.val)) =
        (1 / (q : ℝ)) * ∑ z : Spectral.localSet K,
          Spectral.projConfR K (some x.val) (some z.val) *
          Spectral.projConfR K (some y.val) (some z.val) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Spectral.projConfR_symm hq (some z.val) (some y.val)]
      have hsq : (1 / Real.sqrt (q : ℝ)) * (1 / Real.sqrt (q : ℝ)) = 1 / (q : ℝ) := by
        rw [one_div_mul_one_div, Real.mul_self_sqrt hq_pos.le]
      calc _ = ((1 / Real.sqrt (q : ℝ)) * (1 / Real.sqrt (q : ℝ))) *
              (Spectral.projConfR K (some x.val) (some z.val) *
               Spectral.projConfR K (some y.val) (some z.val)) := by ring
        _ = _ := by rw [hsq]
    rw [hLHS, hsumD]
    simp_rw [hmask, sub_mul, Finset.sum_sub_distrib, hmarks]
    simp only [quartetV]
    have hsplit4 : ∑ z : Option K,
        (1 + Spectral.projConfR K none z * Spectral.projConfR K (some 0) z +
             Spectral.projConfR K none z * Spectral.projConfR K (some 1) z +
             Spectral.projConfR K (some 0) z * Spectral.projConfR K (some 1) z) / 4 *
          (Spectral.projConfR K (some x.val) z * Spectral.projConfR K (some y.val) z) =
        (1 / 4 : ℝ) * (∑ z : Option K, Spectral.projConfR K (some x.val) z *
            Spectral.projConfR K (some y.val) z) +
        (1 / 4 : ℝ) * (∑ z : Option K, Spectral.projConfR K none z *
            Spectral.projConfR K (some 0) z * Spectral.projConfR K (some x.val) z *
            Spectral.projConfR K (some y.val) z) +
        (1 / 4 : ℝ) * (∑ z : Option K, Spectral.projConfR K none z *
            Spectral.projConfR K (some 1) z * Spectral.projConfR K (some x.val) z *
            Spectral.projConfR K (some y.val) z) +
        (1 / 4 : ℝ) * (∑ z : Option K, Spectral.projConfR K (some 0) z *
            Spectral.projConfR K (some 1) z * Spectral.projConfR K (some x.val) z *
            Spectral.projConfR K (some y.val) z) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z _ => by ring
    rw [hsplit4, horth, mul_zero, zero_add]
    have hsqrt_sq : Real.sqrt (Fintype.card K : ℝ) ^ 2 = (q : ℝ) := Real.sq_sqrt hq_pos.le
    have hsqrt_ne : Real.sqrt (Fintype.card K : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hq_pos)
    field_simp [hq_pos.ne', hsqrt_ne]
    rw [hsqrt_sq]
    ring

/-- Newton's fourth-power identity for `±1`-valued signs (`lem:mu`):
`∑_{distinct (x₁,x₂,x₃,x₄) ∈ S⁴} s(x₁) s(x₂) s(x₃) s(x₄) = g⁴ - (6n - 8) g² + 3n(n - 2)`. -/
theorem sum_orderedQuadruples_signs {α : Type*} [DecidableEq α] (S : Finset α) (s : α → ℝ)
    (hs : ∀ x ∈ S, s x ^ 2 = 1) :
    let g : ℝ := ∑ x ∈ S, s x
    ∑ q ∈ orderedQuadruples S, s q.1 * s q.2.1 * s q.2.2.1 * s q.2.2.2 =
      g ^ 4 - (6 * (S.card : ℝ) - 8) * g ^ 2 + 3 * (S.card : ℝ) * ((S.card : ℝ) - 2) := by
  -- Prove simultaneously for ordered pairs (`g² - n`), ordered triples (`g³ - (3n - 2) g`), and
  -- ordered quadruples by induction on `S`!
  have hpairs : ∀ (A : Finset α), (∀ x ∈ A, s x ^ 2 = 1) →
      ∑ p ∈ (A ×ˢ A).filter (fun p => p.1 ≠ p.2), s p.1 * s p.2 =
        (∑ x ∈ A, s x) ^ 2 - (A.card : ℝ) := fun A hA => by
    have htot : (∑ x ∈ A, s x) ^ 2 = ∑ p ∈ A ×ˢ A, s p.1 * s p.2 := by
      rw [sq, Finset.sum_product, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => by rw [Finset.mul_sum]
    have hdiag : ∑ p ∈ (A ×ˢ A).filter (fun p => p.1 = p.2), s p.1 * s p.2 = (A.card : ℝ) := by
      have hbij : ∑ p ∈ (A ×ˢ A).filter (fun p => p.1 = p.2), s p.1 * s p.2 = ∑ x ∈ A, s x ^ 2 := by
        refine Finset.sum_bij (fun p _ => p.1)
          (fun p hp => (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)
          (fun p₁ hp₁ p₂ hp₂ h => Prod.ext h (by
            have e1 := (Finset.mem_filter.mp hp₁).2; have e2 := (Finset.mem_filter.mp hp₂).2
            rw [← e1, ← e2, h]))
          (fun x hx => ⟨(x, x), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hx⟩, rfl⟩, rfl⟩)
          (fun p hp => by rw [(Finset.mem_filter.mp hp).2, sq])
      rw [hbij, Finset.sum_congr rfl fun x hx => hA x hx]; simp
    have hpart := Finset.sum_filter_add_sum_filter_not (A ×ˢ A) (fun p : α × α => p.1 = p.2)
      (fun p => s p.1 * s p.2)
    linarith
  have htriples : ∀ (A : Finset α), (∀ x ∈ A, s x ^ 2 = 1) →
      ∑ t ∈ Spectral.orderedTriples A, s t.1 * s t.2.1 * s t.2.2 =
        (∑ x ∈ A, s x) ^ 3 - (3 * (A.card : ℝ) - 2) * (∑ x ∈ A, s x) := fun A hA => by
    -- Sum over `t.1 ∈ A` and `t.2 ∈ pairs (A.erase t.1)`!
    have hsplit : ∑ t ∈ Spectral.orderedTriples A, s t.1 * s t.2.1 * s t.2.2 =
        ∑ x ∈ A, s x * ∑ p ∈ ((A.erase x) ×ˢ (A.erase x)).filter (fun p => p.1 ≠ p.2),
          s p.1 * s p.2 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_sigma']
      refine Finset.sum_bij (fun t _ => ⟨t.1, (t.2.1, t.2.2)⟩) ?_ ?_ ?_ ?_
      · intro t ht
        have hm := Finset.mem_filter.mp ht
        rcases Finset.mem_product.mp hm.1 with ⟨h0, h12⟩
        rcases Finset.mem_product.mp h12 with ⟨h1, h2⟩
        exact Finset.mem_sigma.mpr ⟨h0, Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨hm.2.1.symm, h1⟩,
            Finset.mem_erase.mpr ⟨hm.2.2.1.symm, h2⟩⟩, hm.2.2.2⟩⟩
      · intro t₁ _ t₂ _ h
        have h1 : t₁.1 = t₂.1 := congrArg Sigma.fst h
        have h2 : (t₁.2.1, t₁.2.2) = (t₂.2.1, t₂.2.2) := by
          simpa using (Sigma.mk.inj_iff.mp h).2
        exact Prod.ext h1 (Prod.ext (congrArg Prod.fst h2) (congrArg Prod.snd h2))
      · intro ⟨x, p⟩ hxp
        rcases Finset.mem_sigma.mp hxp with ⟨hx, hp⟩
        have hpm := Finset.mem_filter.mp hp
        rcases Finset.mem_product.mp hpm.1 with ⟨hp1, hp2⟩
        exact ⟨(x, p.1, p.2), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hx, Finset.mem_product.mpr ⟨Finset.mem_of_mem_erase hp1,
            Finset.mem_of_mem_erase hp2⟩⟩,
            (Finset.ne_of_mem_erase hp1).symm, (Finset.ne_of_mem_erase hp2).symm, hpm.2⟩, rfl⟩
      · intro t _; ring
    rw [hsplit]
    set g := ∑ x ∈ A, s x
    have hterm : ∀ x ∈ A, s x *
        ∑ p ∈ ((A.erase x) ×ˢ (A.erase x)).filter (fun p => p.1 ≠ p.2), s p.1 * s p.2 =
        s x * (g ^ 2 - 2 * g * s x + 1 - ((A.card : ℝ) - 1)) := fun x hx => by
      rw [hpairs (A.erase x) (fun y hy => hA y (Finset.mem_of_mem_erase hy))]
      have hsum_er : ∑ y ∈ A.erase x, s y = g - s x := by
        have := Finset.add_sum_erase A s hx; linarith
      have hcard_er : ((A.erase x).card : ℝ) = (A.card : ℝ) - 1 := by
        rw [Finset.card_erase_of_mem hx,
          Nat.cast_sub (Finset.one_le_card.mpr ⟨x, hx⟩), Nat.cast_one]
      rw [hsum_er, hcard_er]
      have hx2 : s x ^ 2 = 1 := hA x hx
      linear_combination s x * hx2
    rw [Finset.sum_congr rfl hterm]
    have hterm2 : ∀ x ∈ A, s x * (g ^ 2 - 2 * g * s x + 1 - ((A.card : ℝ) - 1)) =
        s x * (g ^ 2 - (A.card : ℝ) + 2) - 2 * g := fun x hx => by
      have hx2 : s x ^ 2 = 1 := hA x hx
      linear_combination -2 * g * hx2
    rw [Finset.sum_congr rfl hterm2, Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const,
      nsmul_eq_mul]
    ring
  -- Now do the exact same 1-step peeling for `orderedQuadruples S`!
  have hsplit : ∑ q ∈ orderedQuadruples S, s q.1 * s q.2.1 * s q.2.2.1 * s q.2.2.2 =
      ∑ x ∈ S, s x * ∑ t ∈ Spectral.orderedTriples (S.erase x), s t.1 * s t.2.1 * s t.2.2 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun q _ => ⟨q.1, q.2⟩) ?_ ?_ ?_ ?_
    · intro q hq
      have hm := Finset.mem_filter.mp hq
      rcases Finset.mem_product.mp hm.1 with ⟨h0, h123⟩
      rcases Finset.mem_product.mp h123 with ⟨h1, h23⟩
      rcases Finset.mem_product.mp h23 with ⟨h2, h3⟩
      exact Finset.mem_sigma.mpr ⟨h0, Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨hm.2.1.symm, h1⟩,
          Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨hm.2.2.1.symm, h2⟩,
            Finset.mem_erase.mpr ⟨hm.2.2.2.1.symm, h3⟩⟩⟩,
          hm.2.2.2.2.1, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2⟩⟩
    · intro q₁ _ q₂ _ h
      exact Prod.ext (congrArg Sigma.fst h) (by simpa using (Sigma.mk.inj_iff.mp h).2)
    · intro ⟨x, t⟩ hxt
      rcases Finset.mem_sigma.mp hxt with ⟨hx, ht⟩
      have htm := Finset.mem_filter.mp ht
      rcases Finset.mem_product.mp htm.1 with ⟨h1, h23⟩
      rcases Finset.mem_product.mp h23 with ⟨h2, h3⟩
      exact ⟨(x, t), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hx, Finset.mem_product.mpr ⟨Finset.mem_of_mem_erase h1,
          Finset.mem_product.mpr ⟨Finset.mem_of_mem_erase h2, Finset.mem_of_mem_erase h3⟩⟩⟩,
          (Finset.ne_of_mem_erase h1).symm, (Finset.ne_of_mem_erase h2).symm,
          (Finset.ne_of_mem_erase h3).symm, htm.2.1, htm.2.2.1, htm.2.2.2⟩, rfl⟩
    · intro q _; ring
  intro g
  rw [hsplit]
  have hterm : ∀ x ∈ S, s x * ∑ t ∈ Spectral.orderedTriples (S.erase x), s t.1 * s t.2.1 * s t.2.2 =
      s x * (g ^ 3 - (3 * (S.card : ℝ) - 8) * g) +
        (-(3 * g ^ 2) + (3 * (S.card : ℝ) - 6)) := fun x hx => by
    rw [htriples (S.erase x) (fun y hy => hs y (Finset.mem_of_mem_erase hy))]
    have hsum_er : ∑ y ∈ S.erase x, s y = g - s x := by
      have := Finset.add_sum_erase S s hx; linarith
    have hcard_er : ((S.erase x).card : ℝ) = (S.card : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem hx, Nat.cast_sub (Finset.one_le_card.mpr ⟨x, hx⟩), Nat.cast_one]
    rw [hsum_er, hcard_er]
    have hx2 : s x ^ 2 = 1 := hs x hx
    have hx3 : s x ^ 3 = s x := by rw [pow_succ, hx2, one_mul]
    have hx4 : s x ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hx2, one_pow]
    linear_combination (-3 * g ^ 2 + (3 * (S.card : ℝ) - 5)) * hx2 + 3 * g * hx3 - hx4
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const,
    nsmul_eq_mul]
  dsimp only [g]
  ring

/-- Exact finite-`q` fourth-moment identity (`lem:mu` Part 1):
for any projective clique `S` of size `n ≥ 4`,
`√q * ∑_{q ∈ orderedQuadruples S} V_q` equals
`n (n - 1)_4 + ∑_{z ∉ S} (g_z⁴ - (6n - 8) g_z² + 3n(n - 2))`. -/
theorem quartetV_clique_fourth_moment (hq : Fintype.card K % 4 = 1) (S : Finset (Option K))
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Spectral.projConfR K x y = 1) :
    let gVal : Option K → ℝ := fun z => ∑ x ∈ S, Spectral.projConfR K z x
    Real.sqrt (Fintype.card K : ℝ) *
        ∑ t ∈ orderedQuadruples S, quartetV K t.1 t.2.1 t.2.2.1 t.2.2.2 =
      (S.card : ℝ) * ((Nat.descFactorial (S.card - 1) 4 : ℕ) : ℝ) +
        ∑ z ∈ Finset.univ \ S,
          (gVal z ^ 4 - (6 * (S.card : ℝ) - 8) * gVal z ^ 2 +
            3 * (S.card : ℝ) * ((S.card : ℝ) - 2)) := by
  intro gVal
  have hsqrt_ne : Real.sqrt (Fintype.card K : ℝ) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos (α := K)))
  simp only [quartetV, ← Finset.mul_sum]
  rw [← mul_assoc, mul_one_div_cancel hsqrt_ne, one_mul, Finset.sum_comm]
  have hpart : (∑ z : Option K, ∑ t ∈ orderedQuadruples S,
        Spectral.projConfR K t.1 z * Spectral.projConfR K t.2.1 z *
        Spectral.projConfR K t.2.2.1 z * Spectral.projConfR K t.2.2.2 z) =
      (∑ z ∈ S, ∑ t ∈ orderedQuadruples S,
        Spectral.projConfR K t.1 z * Spectral.projConfR K t.2.1 z *
        Spectral.projConfR K t.2.2.1 z * Spectral.projConfR K t.2.2.2 z) +
      (∑ z ∈ Finset.univ \ S, ∑ t ∈ orderedQuadruples S,
        Spectral.projConfR K t.1 z * Spectral.projConfR K t.2.1 z *
        Spectral.projConfR K t.2.2.1 z * Spectral.projConfR K t.2.2.2 z) := by
    rw [← Finset.sum_union Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset (Finset.subset_univ _)]
  rw [hpart]
  congr 1
  · -- Interior rows `z ∈ S`: only quadruples in `S.erase z` survive, each contributing `1`!
    have hint : ∀ z ∈ S,
        ∑ t ∈ orderedQuadruples S,
          Spectral.projConfR K t.1 z * Spectral.projConfR K t.2.1 z *
          Spectral.projConfR K t.2.2.1 z * Spectral.projConfR K t.2.2.2 z =
        ((Nat.descFactorial (S.card - 1) 4 : ℕ) : ℝ) := fun z hz => by
      have hsub : orderedQuadruples (S.erase z) ⊆ orderedQuadruples S := by
        intro t ht
        have hm := Finset.mem_filter.mp ht
        rcases Finset.mem_product.mp hm.1 with ⟨h0, h123⟩
        rcases Finset.mem_product.mp h123 with ⟨h1, h23⟩
        rcases Finset.mem_product.mp h23 with ⟨h2, h3⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_of_mem_erase h0,
          Finset.mem_product.mpr ⟨Finset.mem_of_mem_erase h1,
            Finset.mem_product.mpr ⟨Finset.mem_of_mem_erase h2, Finset.mem_of_mem_erase h3⟩⟩⟩, hm.2⟩
      rw [← Finset.sum_subset hsub]
      · have hone : ∀ t ∈ orderedQuadruples (S.erase z),
            Spectral.projConfR K t.1 z * Spectral.projConfR K t.2.1 z *
            Spectral.projConfR K t.2.2.1 z * Spectral.projConfR K t.2.2.2 z = 1 := by
          intro t ht
          have hm := Finset.mem_filter.mp ht
          rcases Finset.mem_product.mp hm.1 with ⟨h0, h123⟩
          rcases Finset.mem_product.mp h123 with ⟨h1, h23⟩
          rcases Finset.mem_product.mp h23 with ⟨h2, h3⟩
          rw [hS _ (Finset.mem_of_mem_erase h0) z hz (Finset.ne_of_mem_erase h0),
            hS _ (Finset.mem_of_mem_erase h1) z hz (Finset.ne_of_mem_erase h1),
            hS _ (Finset.mem_of_mem_erase h2) z hz (Finset.ne_of_mem_erase h2),
            hS _ (Finset.mem_of_mem_erase h3) z hz (Finset.ne_of_mem_erase h3)]; ring
        rw [Finset.sum_congr rfl hone, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hcard4 : ∀ (A : Finset (Option K)),
            (orderedQuadruples A).card = Nat.descFactorial A.card 4 := by
          intro A
          have hbij : (orderedQuadruples A).card =
              ∑ x ∈ A, (Spectral.orderedTriples (A.erase x)).card := by
            rw [← Finset.card_sigma]
            refine Finset.card_bij (fun q _ => ⟨q.1, q.2⟩) ?_ ?_ ?_
            · intro q hq
              have hm := Finset.mem_filter.mp hq
              rcases Finset.mem_product.mp hm.1 with ⟨h0, h123⟩
              rcases Finset.mem_product.mp h123 with ⟨h1, h23⟩
              rcases Finset.mem_product.mp h23 with ⟨h2, h3⟩
              exact Finset.mem_sigma.mpr ⟨h0, Finset.mem_filter.mpr
                ⟨Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨hm.2.1.symm, h1⟩,
                  Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨hm.2.2.1.symm, h2⟩,
                    Finset.mem_erase.mpr ⟨hm.2.2.2.1.symm, h3⟩⟩⟩,
                  hm.2.2.2.2.1, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2⟩⟩
            · intro q₁ _ q₂ _ h
              exact Prod.ext (congrArg Sigma.fst h) (by simpa using (Sigma.mk.inj_iff.mp h).2)
            · intro ⟨x, t⟩ hxt
              rcases Finset.mem_sigma.mp hxt with ⟨hx, ht⟩
              have htm := Finset.mem_filter.mp ht
              rcases Finset.mem_product.mp htm.1 with ⟨h1, h23⟩
              rcases Finset.mem_product.mp h23 with ⟨h2, h3⟩
              exact ⟨(x, t), Finset.mem_filter.mpr
                ⟨Finset.mem_product.mpr ⟨hx, Finset.mem_product.mpr ⟨Finset.mem_of_mem_erase h1,
                  Finset.mem_product.mpr ⟨Finset.mem_of_mem_erase h2, Finset.mem_of_mem_erase h3⟩⟩⟩,
                  (Finset.ne_of_mem_erase h1).symm, (Finset.ne_of_mem_erase h2).symm,
                  (Finset.ne_of_mem_erase h3).symm, htm.2.1, htm.2.2.1, htm.2.2.2⟩, rfl⟩
          rw [hbij]
          have hterm : ∀ x ∈ A, (Spectral.orderedTriples (A.erase x)).card =
              Nat.descFactorial (A.card - 1) 3 := fun x hx => by
            rw [Spectral.card_orderedTriples, Finset.card_erase_of_mem hx]
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
          cases hA : A.card with
          | zero => simp
          | succ m =>
            simp only [Nat.add_sub_cancel, Nat.descFactorial_succ, Nat.descFactorial_zero,
              Nat.sub_zero, mul_one]
            have h2 : m + 1 - 2 = m - 1 := by omega
            have h3 : m + 1 - 3 = m - 2 := by omega
            rw [h2, h3]
            ring
        rw [hcard4 (S.erase z), Finset.card_erase_of_mem hz]
      · intro t ht hnot
        have hm := Finset.mem_filter.mp ht
        rcases Finset.mem_product.mp hm.1 with ⟨h0, h123⟩
        rcases Finset.mem_product.mp h123 with ⟨h1, h23⟩
        rcases Finset.mem_product.mp h23 with ⟨h2, h3⟩
        have hor : t.1 = z ∨ t.2.1 = z ∨ t.2.2.1 = z ∨ t.2.2.2 = z := by
          by_contra hall; push Not at hall
          exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_erase.mpr ⟨hall.1, h0⟩, Finset.mem_product.mpr
              ⟨Finset.mem_erase.mpr ⟨hall.2.1, h1⟩, Finset.mem_product.mpr
                ⟨Finset.mem_erase.mpr ⟨hall.2.2.1, h2⟩,
                  Finset.mem_erase.mpr ⟨hall.2.2.2, h3⟩⟩⟩⟩, hm.2⟩)
        rcases hor with rfl | rfl | rfl | rfl <;> simp [Spectral.projConfR_diag hq]
    rw [Finset.sum_congr rfl hint, Finset.sum_const, nsmul_eq_mul]
  · -- Exterior rows `z ∉ S`: direct application of `sum_orderedQuadruples_signs`!
    refine Finset.sum_congr rfl fun z hz => ?_
    have hzS : z ∉ S := (Finset.mem_sdiff.mp hz).2
    have hsym : ∀ t ∈ orderedQuadruples S,
        Spectral.projConfR K t.1 z * Spectral.projConfR K t.2.1 z *
        Spectral.projConfR K t.2.2.1 z * Spectral.projConfR K t.2.2.2 z =
        Spectral.projConfR K z t.1 * Spectral.projConfR K z t.2.1 *
        Spectral.projConfR K z t.2.2.1 * Spectral.projConfR K z t.2.2.2 := fun t _ => by
      rw [Spectral.projConfR_symm hq t.1 z, Spectral.projConfR_symm hq t.2.1 z,
        Spectral.projConfR_symm hq t.2.2.1 z, Spectral.projConfR_symm hq t.2.2.2 z]
    rw [Finset.sum_congr rfl hsym]
    exact sum_orderedQuadruples_signs S (fun x => Spectral.projConfR K z x) fun x hx =>
      Spectral.projConfR_sq_eq_one_of_ne hq (fun h => hzS (h ▸ hx))

/-- On any projective clique `S`, `quartetV` is invariant under any `tripleChart` of `S`. -/
lemma quartetV_clique_chart_eq (hq : Fintype.card K % 4 = 1) (S : Finset (Option K))
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Spectral.projConfR K x y = 1)
    {t₀ t₁ t₂ : Option K} (ht₀ : t₀ ∈ S) (ht₁ : t₁ ∈ S) (ht₂ : t₂ ∈ S)
    (h01 : t₀ ≠ t₁) (h02 : t₀ ≠ t₂) (h12 : t₁ ≠ t₂)
    {a b c d : Option K} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) :
    let g := Spectral.tripleChart h01 h02 h12
    quartetV K (Spectral.pgl2Act g a) (Spectral.pgl2Act g b)
        (Spectral.pgl2Act g c) (Spectral.pgl2Act g d) = quartetV K a b c d := by
  intro g
  rcases Matrix.ProjGenLinGroup.mk_surjective g with ⟨G, hG⟩
  rw [← hG, quartetV_switching hq G a b c d]
  have hspec : Spectral.pgl2Act g t₀ = none ∧ Spectral.pgl2Act g t₁ = some 0 ∧
      Spectral.pgl2Act g t₂ = some 1 := Spectral.tripleChart_spec h01 h02 h12
  rw [← hG] at hspec
  have hsw := fun u v => Spectral.projConfR_switching hq G u v
  have hdet1 : (quadraticChar K (G : Matrix (Fin 2) (Fin 2) K).det : ℝ) = 1 := by
    have htri : Spectral.projConfR K (Spectral.pgl2Act (Matrix.ProjGenLinGroup.mk G) t₀)
          (Spectral.pgl2Act (Matrix.ProjGenLinGroup.mk G) t₁) *
        Spectral.projConfR K (Spectral.pgl2Act (Matrix.ProjGenLinGroup.mk G) t₁)
          (Spectral.pgl2Act (Matrix.ProjGenLinGroup.mk G) t₂) *
        Spectral.projConfR K (Spectral.pgl2Act (Matrix.ProjGenLinGroup.mk G) t₂)
          (Spectral.pgl2Act (Matrix.ProjGenLinGroup.mk G) t₀) =
        (quadraticChar K (G : Matrix (Fin 2) (Fin 2) K).det : ℝ) *
          (Spectral.projConfR K t₀ t₁ * Spectral.projConfR K t₁ t₂ *
            Spectral.projConfR K t₂ t₀) := by
      simp only [Spectral.projConfR_eq hq]
      exact_mod_cast Spectral.projConferenceMatrix_triangle_switching hq G t₀ t₁ t₂
    rw [hspec.1, hspec.2.1, hspec.2.2, Spectral.projConfR_none_some hq 0,
      Spectral.projConfR_some_some hq 0 1, Spectral.projConfR_some_none hq 1,
      hS t₀ ht₀ t₁ ht₁ h01, hS t₁ ht₁ t₂ ht₂ h12, Spectral.projConfR_symm hq t₂ t₀,
      hS t₀ ht₀ t₂ ht₂ h02, zero_sub, Basic.quadraticChar_neg_one_of_card_mod_four hq] at htri
    norm_num at htri
    exact htri.symm
  have hsq : ∀ u : Option K, (quadraticChar K (Spectral.switchScale G u : K) : ℝ) ^ 2 = 1 :=
    fun u => by exact_mod_cast quadraticChar_sq_one (Spectral.switchScale G u).ne_zero
  have h01' : (quadraticChar K (Spectral.switchScale G t₁ : K) : ℝ) =
      (quadraticChar K (Spectral.switchScale G t₀ : K) : ℝ) := by
    have h := hsw t₀ t₁
    rw [hspec.1, hspec.2.1, hdet1, one_mul, hS t₀ ht₀ t₁ ht₁ h01,
      Spectral.projConfR_none_some hq 0] at h
    linear_combination -(quadraticChar K (Spectral.switchScale G t₁ : K) : ℝ) * hsq t₀ -
      (quadraticChar K (Spectral.switchScale G t₀ : K) : ℝ) * h
  have h02' : (quadraticChar K (Spectral.switchScale G t₂ : K) : ℝ) =
      (quadraticChar K (Spectral.switchScale G t₀ : K) : ℝ) := by
    have h := hsw t₀ t₂
    rw [hspec.1, hspec.2.2, hdet1, one_mul, hS t₀ ht₀ t₂ ht₂ h02,
      Spectral.projConfR_none_some hq 1] at h
    linear_combination -(quadraticChar K (Spectral.switchScale G t₂ : K) : ℝ) * hsq t₀ -
      (quadraticChar K (Spectral.switchScale G t₀ : K) : ℝ) * h
  have hconst : ∀ x ∈ S, (quadraticChar K (Spectral.switchScale G x : K) : ℝ) =
      (quadraticChar K (Spectral.switchScale G t₀ : K) : ℝ) := by
    intro x hx
    by_cases hx0 : x = t₀
    · rw [hx0]
    · by_cases hx1 : x = t₁
      · rw [hx1, h01']
      · by_cases hx2 : x = t₂
        · rw [hx2, h02']
        · have hloc := Spectral.projConfR_maps_to_localSet hq
            (Spectral.tripleChart_spec h01 h02 h12).1
            (Spectral.tripleChart_spec h01 h02 h12).2.1
            (Spectral.tripleChart_spec h01 h02 h12).2.2
            (hS t₀ ht₀ t₁ ht₁ h01) (hS t₀ ht₀ t₂ ht₂ h02) (hS t₁ ht₁ t₂ ht₂ h12)
            (hS t₀ ht₀ x hx (Ne.symm hx0)) (hS t₁ ht₁ x hx (Ne.symm hx1))
            (hS t₂ ht₂ x hx (Ne.symm hx2))
          rcases hloc with ⟨y, _, hgy⟩
          change Spectral.pgl2Act g x = some y at hgy
          rw [← hG] at hgy
          have h := hsw t₀ x
          rw [hspec.1, hgy, hdet1, one_mul, hS t₀ ht₀ x hx (Ne.symm hx0),
            Spectral.projConfR_none_some hq y] at h
          linear_combination -(quadraticChar K (Spectral.switchScale G x : K) : ℝ) * hsq t₀ -
            (quadraticChar K (Spectral.switchScale G t₀ : K) : ℝ) * h
  rw [hconst a ha, hconst b hb, hconst c hc, hconst d hd]
  have h4 : (quadraticChar K (Spectral.switchScale G t₀ : K) : ℝ) *
      (quadraticChar K (Spectral.switchScale G t₀ : K) : ℝ) *
      (quadraticChar K (Spectral.switchScale G t₀ : K) : ℝ) *
      (quadraticChar K (Spectral.switchScale G t₀ : K) : ℝ) = 1 := by
    have := hsq t₀; nlinarith
  rw [h4, one_mul]

/-- Per-triple quadratic form `⟨v_t, B_b v_t⟩` on a projective clique `S`. -/
private lemma cliqueChartVec_quad_opBb (hq : Fintype.card K % 4 = 1) (S : Finset (Option K))
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Spectral.projConfR K x y = 1) (b : ℝ)
    {t : Option K × Option K × Option K} (ht : t ∈ Spectral.orderedTriples S) :
    dotProduct (Spectral.cliqueChartVec S t) (opBb K b *ᵥ Spectral.cliqueChartVec S t) =
      (1 / (4 * Real.sqrt (Fintype.card K : ℝ) * ((S.card - 3 : ℕ) : ℝ))) *
        ∑ p ∈ ((S \ {t.1, t.2.1, t.2.2}) ×ˢ (S \ {t.1, t.2.1, t.2.2})).filter
            (fun p => p.1 ≠ p.2),
          (quartetV K t.1 t.2.1 p.1 p.2 + quartetV K t.1 t.2.2 p.1 p.2 +
            quartetV K t.2.1 t.2.2 p.1 p.2) := by
  classical
  have hm := Finset.mem_filter.mp ht
  rcases Finset.mem_product.mp hm.1 with ⟨ht0, h12⟩
  rcases Finset.mem_product.mp h12 with ⟨ht1, ht2⟩
  rcases hm.2 with ⟨h01, h02, h12'⟩
  set g := Spectral.tripleChart h01 h02 h12'
  let S' : Finset (Option K) := S \ {t.1, t.2.1, t.2.2}
  have hS'_maps : ∀ u ∈ S', ∃ x : Spectral.localSet K, Spectral.pgl2Act g u = some x.val := by
    intro u hu
    rcases Finset.mem_sdiff.mp hu with ⟨huS, hun⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hun
    rcases Spectral.projConfR_maps_to_localSet hq
        (Spectral.tripleChart_spec h01 h02 h12').1
        (Spectral.tripleChart_spec h01 h02 h12').2.1
        (Spectral.tripleChart_spec h01 h02 h12').2.2
        (hS t.1 ht0 t.2.1 ht1 h01) (hS t.1 ht0 t.2.2 ht2 h02) (hS t.2.1 ht1 t.2.2 ht2 h12')
        (hS t.1 ht0 u huS (Ne.symm hun.1)) (hS t.2.1 ht1 u huS (Ne.symm hun.2.1))
        (hS t.2.2 ht2 u huS (Ne.symm hun.2.2)) with ⟨x, hxD, hgx⟩
    exact ⟨⟨x, hxD⟩, hgx⟩
  have hvec : ∀ x : Spectral.localSet K,
      Spectral.cliqueChartVec S t x =
        if Spectral.pgl2Act g⁻¹ (some x.val) ∈ S' then
          1 / Real.sqrt ((S.card - 3 : ℕ) : ℝ) else 0 := fun x => by
    simp only [Spectral.cliqueChartVec, ht, ↓reduceDIte, one_div, g, S']
  set c := 1 / Real.sqrt ((S.card - 3 : ℕ) : ℝ)
  have hcsq : c * c = 1 / ((S.card - 3 : ℕ) : ℝ) := by
    simp only [c, one_div_mul_one_div, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  have hquad : dotProduct (Spectral.cliqueChartVec S t)
        (opBb K b *ᵥ Spectral.cliqueChartVec S t) =
      (c * c) * ∑ u ∈ S', ∑ v ∈ S',
        if u = v then 0 else
          (1 / (4 * Real.sqrt (Fintype.card K : ℝ))) *
            (quartetV K t.1 t.2.1 u v + quartetV K t.1 t.2.2 u v +
              quartetV K t.2.1 t.2.2 u v) := by
    simp only [dotProduct, Matrix.mulVec, hvec]
    let img : Finset (Spectral.localSet K) :=
      Finset.univ.filter fun x => Spectral.pgl2Act g⁻¹ (some x.val) ∈ S'
    have hinner : ∀ x : Spectral.localSet K,
        ∑ y : Spectral.localSet K,
          opBb K b x y * (if Spectral.pgl2Act g⁻¹ (some y.val) ∈ S' then c else 0) =
        c * ∑ y ∈ img, opBb K b x y := fun x => by
      rw [Finset.mul_sum, Finset.sum_filter]
      exact Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
    simp_rw [hinner]
    have houter : ∑ x : Spectral.localSet K,
          (if Spectral.pgl2Act g⁻¹ (some x.val) ∈ S' then c else 0) *
            (c * ∑ y ∈ img, opBb K b x y) =
        (c * c) * ∑ x ∈ img, ∑ y ∈ img, opBb K b x y := by
      rw [Finset.mul_sum, Finset.sum_filter]
      exact Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
    rw [houter]; congr 1
    refine Finset.sum_bij (fun x _ => Spectral.pgl2Act g⁻¹ (some x.val))
      (fun x hx => (Finset.mem_filter.mp hx).2)
      (fun x₁ _ x₂ _ h =>
        Subtype.ext (Option.some_injective _ ((Spectral.pgl2Act_bijective g⁻¹).1 h)))
      (fun u hu => by
        rcases hS'_maps u hu with ⟨x, hx⟩
        exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simp [← hx, ← Spectral.pgl2Act_mul, Spectral.pgl2Act_one, hu]⟩,
          by simp [← hx, ← Spectral.pgl2Act_mul, Spectral.pgl2Act_one]⟩)
      (fun x hx => ?_)
    refine Finset.sum_bij (fun y _ => Spectral.pgl2Act g⁻¹ (some y.val))
      (fun y hy => (Finset.mem_filter.mp hy).2)
      (fun y₁ _ y₂ _ h =>
        Subtype.ext (Option.some_injective _ ((Spectral.pgl2Act_bijective g⁻¹).1 h)))
      (fun v hv => by
        rcases hS'_maps v hv with ⟨y, hy⟩
        exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simp [← hy, ← Spectral.pgl2Act_mul, Spectral.pgl2Act_one, hv]⟩,
          by simp [← hy, ← Spectral.pgl2Act_mul, Spectral.pgl2Act_one]⟩)
      (fun y hy => ?_)
    set u := Spectral.pgl2Act g⁻¹ (some x.val)
    set v := Spectral.pgl2Act g⁻¹ (some y.val)
    have hu' : u ∈ S' := (Finset.mem_filter.mp hx).2
    have hv' : v ∈ S' := (Finset.mem_filter.mp hy).2
    have hgu : Spectral.pgl2Act g u = some x.val := by
      simp [u, ← Spectral.pgl2Act_mul, Spectral.pgl2Act_one]
    have hgv : Spectral.pgl2Act g v = some y.val := by
      simp [v, ← Spectral.pgl2Act_mul, Spectral.pgl2Act_one]
    have hiff_eq : x = y ↔ u = v := by
      constructor
      · intro h; subst h; rfl
      · intro h; exact Subtype.ext (Option.some_injective _ (hgu.symm.trans (by rw [h, hgv])))
    by_cases hxy : x = y
    · have huv : u = v := hiff_eq.mp hxy
      simp [hxy, huv, opBb, opB0, opB1]
    · have huv : u ≠ v := fun h => hxy (hiff_eq.mpr h)
      rcases Finset.mem_sdiff.mp hu' with ⟨huS, hun⟩
      rcases Finset.mem_sdiff.mp hv' with ⟨hvS, hvn⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hun hvn
      have hCxy : Spectral.projConfR K (some x.val) (some y.val) = 1 := by
        rw [← hgu, ← hgv]
        have hsw := Spectral.projConfR_chart_switching hq
          (Spectral.tripleChart_spec h01 h02 h12').1
          (Spectral.tripleChart_spec h01 h02 h12').2.1
          (Spectral.tripleChart_spec h01 h02 h12').2.2
          (hS t.1 ht0 t.2.1 ht1 h01) (hS t.1 ht0 t.2.2 ht2 h02) (hS t.2.1 ht1 t.2.2 ht2 h12')
          hun.1 hvn.1
        rw [hsw, hS t.1 ht0 u huS (Ne.symm hun.1), hS t.1 ht0 v hvS (Ne.symm hvn.1),
          hS u huS v hvS huv]
        ring
      have hinv := fun (a b : Option K) (ha : a ∈ S) (hb : b ∈ S) =>
        quartetV_clique_chart_eq hq S hS ht0 ht1 ht2 h01 h02 h12' ha hb huS hvS
      have hV1 := hinv t.1 t.2.1 ht0 ht1
      have hV2 := hinv t.1 t.2.2 ht0 ht2
      have hV3 := hinv t.2.1 t.2.2 ht1 ht2
      dsimp only at hV1 hV2 hV3
      rw [(Spectral.tripleChart_spec h01 h02 h12').1,
        (Spectral.tripleChart_spec h01 h02 h12').2.1, hgu, hgv] at hV1
      rw [(Spectral.tripleChart_spec h01 h02 h12').1,
        (Spectral.tripleChart_spec h01 h02 h12').2.2, hgu, hgv] at hV2
      rw [(Spectral.tripleChart_spec h01 h02 h12').2.1,
        (Spectral.tripleChart_spec h01 h02 h12').2.2, hgu, hgv] at hV3
      simp only [opBb, opB0, opB1, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
        smul_eq_mul, hxy, huv, ↓reduceIte, hCxy, one_mul, hV1, hV2, hV3]
      ring
  rw [hquad, hcsq]
  have hprod_sum : ∑ u ∈ S', ∑ v ∈ S',
      (if u = v then (0 : ℝ) else
        (1 / (4 * Real.sqrt (Fintype.card K : ℝ))) *
          (quartetV K t.1 t.2.1 u v + quartetV K t.1 t.2.2 u v + quartetV K t.2.1 t.2.2 u v)) =
      (1 / (4 * Real.sqrt (Fintype.card K : ℝ))) *
        ∑ p ∈ (S' ×ˢ S').filter (fun p => p.1 ≠ p.2),
          (quartetV K t.1 t.2.1 p.1 p.2 + quartetV K t.1 t.2.2 p.1 p.2 +
            quartetV K t.2.1 t.2.2 p.1 p.2) := by
    rw [← Finset.sum_product', Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => by by_cases h : p.1 = p.2 <;> simp [h]
  rw [hprod_sum]; ring

/-- Five-tuple counting identity: summing the three quartet terms over ordered triples `t` and
remaining distinct pairs `p` gives `3 (n - 4) ∑_{q ∈ orderedQuadruples S} V_q`. -/
private lemma sum_orderedTriples_remPairs_quartetV (S : Finset (Option K)) (hn : 5 ≤ S.card) :
    ∑ t ∈ Spectral.orderedTriples S,
      ∑ p ∈ ((S \ {t.1, t.2.1, t.2.2}) ×ˢ (S \ {t.1, t.2.1, t.2.2})).filter
          (fun p => p.1 ≠ p.2),
        (quartetV K t.1 t.2.1 p.1 p.2 + quartetV K t.1 t.2.2 p.1 p.2 +
          quartetV K t.2.1 t.2.2 p.1 p.2) =
      3 * ((S.card : ℝ) - 4) *
        ∑ q ∈ orderedQuadruples S, quartetV K q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  classical
  let remPairs : Option K × Option K × Option K → Finset (Option K × Option K) := fun t =>
    ((S \ {t.1, t.2.1, t.2.2}) ×ˢ (S \ {t.1, t.2.1, t.2.2})).filter (fun p => p.1 ≠ p.2)
  have hproj : ∀ (pick : (Option K × Option K × Option K) → (Option K × Option K) →
      (Option K × Option K × Option K × Option K) × Option K),
      (∀ t ∈ Spectral.orderedTriples S, ∀ p ∈ remPairs t,
        (pick t p).1 ∈ orderedQuadruples S ∧
        (pick t p).2 ∈
          S \ {(pick t p).1.1, (pick t p).1.2.1, (pick t p).1.2.2.1, (pick t p).1.2.2.2}) →
      (∀ q ∈ orderedQuadruples S, ∀ w ∈ S \ {q.1, q.2.1, q.2.2.1, q.2.2.2},
        ∃! tp : (Option K × Option K × Option K) × (Option K × Option K),
          tp.1 ∈ Spectral.orderedTriples S ∧ tp.2 ∈ remPairs tp.1 ∧
          pick tp.1 tp.2 = (q, w)) →
      ∑ t ∈ Spectral.orderedTriples S, ∑ p ∈ remPairs t,
          quartetV K (pick t p).1.1 (pick t p).1.2.1 (pick t p).1.2.2.1 (pick t p).1.2.2.2 =
        ((S.card : ℝ) - 4) *
          ∑ q ∈ orderedQuadruples S, quartetV K q.1 q.2.1 q.2.2.1 q.2.2.2 := by
    intro pick hmem huniq
    rw [Finset.sum_sigma']
    have hrhs : ((S.card : ℝ) - 4) *
          ∑ q ∈ orderedQuadruples S, quartetV K q.1 q.2.1 q.2.2.1 q.2.2.2 =
        ∑ x ∈ (orderedQuadruples S).sigma (fun q => S \ {q.1, q.2.1, q.2.2.1, q.2.2.2}),
          quartetV K x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 := by
      rw [Finset.sum_sigma, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q hq => ?_
      dsimp only
      rw [Finset.sum_const, nsmul_eq_mul]
      have hm := Finset.mem_filter.mp hq
      rcases Finset.mem_product.mp hm.1 with ⟨h0, h123⟩
      rcases Finset.mem_product.mp h123 with ⟨h1, h23⟩
      rcases Finset.mem_product.mp h23 with ⟨h2, h3⟩
      have hsub : ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset (Option K)) ⊆ S := by
        intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl | rfl <;> assumption
      have hcard : (S \ {q.1, q.2.1, q.2.2.1, q.2.2.2}).card = S.card - 4 := by
        rw [Finset.card_sdiff_of_subset hsub,
          Finset.card_insert_of_notMem (by simp [hm.2.1, hm.2.2.1, hm.2.2.2.1]),
          Finset.card_insert_of_notMem (by simp [hm.2.2.2.2.1, hm.2.2.2.2.2.1]),
          Finset.card_insert_of_notMem (by simp [hm.2.2.2.2.2.2]), Finset.card_singleton]
      rw [hcard, Nat.cast_sub (by omega), Nat.cast_ofNat]
    rw [hrhs]
    refine Finset.sum_bij (fun s _ => ⟨(pick s.1 s.2).1, (pick s.1 s.2).2⟩)
      ?_ ?_ ?_ (fun _ _ => rfl)
    · intro s hs
      rcases Finset.mem_sigma.mp hs with ⟨ht, hp⟩
      exact Finset.mem_sigma.mpr (hmem s.1 ht s.2 hp)
    · intro s₁ hs₁ s₂ hs₂ h
      rcases Finset.mem_sigma.mp hs₁ with ⟨ht1, hp1⟩
      rcases Finset.mem_sigma.mp hs₂ with ⟨ht2, hp2⟩
      have h1 := hmem s₁.1 ht1 s₁.2 hp1
      rcases huniq (pick s₁.1 s₁.2).1 h1.1 (pick s₁.1 s₁.2).2 h1.2 with ⟨tp, _, htp_uniq⟩
      have heq1 : (s₁.1, s₁.2) = tp := htp_uniq (s₁.1, s₁.2) ⟨ht1, hp1, rfl⟩
      have heq2 : (s₂.1, s₂.2) = tp := htp_uniq (s₂.1, s₂.2) ⟨ht2, hp2, by
        have hfst := congrArg Sigma.fst h
        have hsnd : (pick s₁.1 s₁.2).2 = (pick s₂.1 s₂.2).2 := by
          simpa using (Sigma.mk.inj_iff.mp h).2
        exact Prod.ext hfst.symm hsnd.symm⟩
      have hpair : (s₁.1, s₁.2) = (s₂.1, s₂.2) := heq1.trans heq2.symm
      exact Sigma.ext (congrArg Prod.fst hpair) (heq_of_eq (congrArg Prod.snd hpair))
    · intro x hx
      rcases Finset.mem_sigma.mp hx with ⟨hq, hw⟩
      rcases huniq x.1 hq x.2 hw with ⟨⟨t, p⟩, ⟨ht, hp, hpick⟩, _⟩
      refine ⟨⟨t, p⟩, Finset.mem_sigma.mpr ⟨ht, hp⟩, ?_⟩
      exact Sigma.ext (congrArg Prod.fst hpick) (heq_of_eq (congrArg Prod.snd hpick))
  have hsum3 : ∀ t, ∑ p ∈ remPairs t,
        (quartetV K t.1 t.2.1 p.1 p.2 + quartetV K t.1 t.2.2 p.1 p.2 +
          quartetV K t.2.1 t.2.2 p.1 p.2) =
      (∑ p ∈ remPairs t, quartetV K t.1 t.2.1 p.1 p.2) +
      (∑ p ∈ remPairs t, quartetV K t.1 t.2.2 p.1 p.2) +
      (∑ p ∈ remPairs t, quartetV K t.2.1 t.2.2 p.1 p.2) := fun t => by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  change ∑ t ∈ Spectral.orderedTriples S, ∑ p ∈ remPairs t,
        (quartetV K t.1 t.2.1 p.1 p.2 + quartetV K t.1 t.2.2 p.1 p.2 +
          quartetV K t.2.1 t.2.2 p.1 p.2) = _
  simp_rw [hsum3, Finset.sum_add_distrib]
  have h1 := hproj (fun t p => ((t.1, t.2.1, p.1, p.2), t.2.2))
    (fun t ht p hp => by
      simp only [remPairs, Spectral.orderedTriples, orderedQuadruples, Finset.mem_filter,
        Finset.mem_product, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
        not_or] at ht hp ⊢
      tauto)
    (fun q hq w hw => by
      refine ⟨((q.1, q.2.1, w), (q.2.2.1, q.2.2.2)), ?_, ?_⟩
      · simp only [remPairs, Spectral.orderedTriples, orderedQuadruples, Finset.mem_filter,
          Finset.mem_product, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
          not_or] at hq hw ⊢
        tauto
      · rintro ⟨⟨a, b, c⟩, ⟨u, v⟩⟩ ⟨_, _, heq⟩
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩; rfl)
  have h2 := hproj (fun t p => ((t.1, t.2.2, p.1, p.2), t.2.1))
    (fun t ht p hp => by
      simp only [remPairs, Spectral.orderedTriples, orderedQuadruples, Finset.mem_filter,
        Finset.mem_product, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
        not_or] at ht hp ⊢
      tauto)
    (fun q hq w hw => by
      refine ⟨((q.1, w, q.2.1), (q.2.2.1, q.2.2.2)), ?_, ?_⟩
      · simp only [remPairs, Spectral.orderedTriples, orderedQuadruples, Finset.mem_filter,
          Finset.mem_product, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
          not_or] at hq hw ⊢
        tauto
      · rintro ⟨⟨a, b, c⟩, ⟨u, v⟩⟩ ⟨_, _, heq⟩
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩; rfl)
  have h3 := hproj (fun t p => ((t.2.1, t.2.2, p.1, p.2), t.1))
    (fun t ht p hp => by
      simp only [remPairs, Spectral.orderedTriples, orderedQuadruples, Finset.mem_filter,
        Finset.mem_product, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
        not_or] at ht hp ⊢
      tauto)
    (fun q hq w hw => by
      refine ⟨((w, q.1, q.2.1), (q.2.2.1, q.2.2.2)), ?_, ?_⟩
      · simp only [remPairs, Spectral.orderedTriples, orderedQuadruples, Finset.mem_filter,
          Finset.mem_product, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
          not_or] at hq hw ⊢
        tauto
      · rintro ⟨⟨a, b, c⟩, ⟨u, v⟩⟩ ⟨_, _, heq⟩
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩; rfl)
  linarith

/-- Exact finite-`q` identity for `lem:mu` Part 2 (, ):
for any projective clique `S` of size `n ≥ 5` and any `b : ℝ`,
`τ(F B_b) = (3 (n - 4) / (4 √q)) * μ_S`, where `μ_S` is the mean of `V_q` on quadruples. -/
theorem tau_cliqueFrame_mul_opBb_eq (hq : Fintype.card K % 4 = 1) (S : Finset (Option K))
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Spectral.projConfR K x y = 1) (hn : 5 ≤ S.card) (b : ℝ) :
    Matrix.trace (Spectral.cliqueFrame S * opBb K b) / ((Spectral.localSet K).card : ℝ) =
      (3 * ((S.card : ℝ) - 4) / (4 * Real.sqrt (Fintype.card K : ℝ))) *
        (((orderedQuadruples S).card : ℝ)⁻¹ *
          ∑ q ∈ orderedQuadruples S, quartetV K q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  classical
  have hq_pos : (0 : ℝ) < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos (α := K)
  have hT_card_pos : 0 < (Spectral.orderedTriples S).card := by
    rw [Spectral.card_orderedTriples, Nat.descFactorial_succ, Nat.descFactorial_succ,
      Nat.descFactorial_one]
    exact Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega))
  have hD_pos : 0 < ((Spectral.localSet K).card : ℝ) := by
    rcases Finset.card_pos.mp hT_card_pos with ⟨t, ht⟩
    have hm := Finset.mem_filter.mp ht
    rcases Finset.mem_product.mp hm.1 with ⟨ht0, h12⟩
    rcases Finset.mem_product.mp h12 with ⟨ht1, ht2⟩
    rcases hm.2 with ⟨h01, h02, h12'⟩
    have hsub : ({t.1, t.2.1, t.2.2} : Finset (Option K)) ⊆ S := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hcard : (S \ {t.1, t.2.1, t.2.2}).card = S.card - 3 := by
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_insert_of_notMem (by simp [h01, h02]),
        Finset.card_insert_of_notMem (by simp [h12']), Finset.card_singleton]
    rcases Finset.card_pos.mp (by omega : 0 < (S \ {t.1, t.2.1, t.2.2}).card) with ⟨u, hu⟩
    rw [Finset.mem_sdiff] at hu
    have hun : u ≠ t.1 ∧ u ≠ t.2.1 ∧ u ≠ t.2.2 := by
      simpa [Finset.mem_insert, Finset.mem_singleton, not_or] using hu.2
    rcases Spectral.projConfR_maps_to_localSet hq
        (Spectral.tripleChart_spec h01 h02 h12').1
        (Spectral.tripleChart_spec h01 h02 h12').2.1
        (Spectral.tripleChart_spec h01 h02 h12').2.2
        (hS t.1 ht0 t.2.1 ht1 h01) (hS t.1 ht0 t.2.2 ht2 h02) (hS t.2.1 ht1 t.2.2 ht2 h12')
        (hS t.1 ht0 u hu.1 hun.1.symm)
        (hS t.2.1 ht1 u hu.1 hun.2.1.symm)
        (hS t.2.2 ht2 u hu.1 hun.2.2.symm) with ⟨x, hxD, _⟩
    exact_mod_cast Finset.card_pos.mpr ⟨x, hxD⟩
  have hBb_symm : (opBb K b).IsSymm := by
    rw [opBb, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul,
      (opB0_isSymm hq).eq, (opB1_isSymm hq).eq]
  have hT_pos : (0 : ℝ) < ((Spectral.orderedTriples S).card : ℝ) := by
    exact_mod_cast hT_card_pos
  have htau : Matrix.trace (Spectral.cliqueFrame S * opBb K b) /
        ((Spectral.localSet K).card : ℝ) =
      ((Spectral.orderedTriples S).card : ℝ)⁻¹ *
        ∑ t ∈ Spectral.orderedTriples S,
          dotProduct (Spectral.cliqueChartVec S t) (opBb K b *ᵥ Spectral.cliqueChartVec S t) := by
    have htr : Matrix.trace (Spectral.cliqueFrame S * opBb K b) =
        (((Spectral.localSet K).card : ℝ) / ((Spectral.orderedTriples S).card : ℝ)) *
          ∑ t ∈ Spectral.orderedTriples S,
            dotProduct (Spectral.cliqueChartVec S t) (opBb K b *ᵥ Spectral.cliqueChartVec S t) := by
      have h1 : Matrix.trace (Spectral.cliqueFrame S * opBb K b) =
          (((Spectral.localSet K).card : ℝ) / ((Spectral.orderedTriples S).card : ℝ)) *
            ∑ i : Spectral.localSet K, ∑ j : Spectral.localSet K,
              ∑ t ∈ Spectral.orderedTriples S,
                Spectral.cliqueChartVec S t i * Spectral.cliqueChartVec S t j * opBb K b j i := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Spectral.cliqueFrame]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_assoc, Finset.sum_mul]
      rw [h1]
      congr 1
      calc ∑ i : Spectral.localSet K, ∑ j : Spectral.localSet K,
              ∑ t ∈ Spectral.orderedTriples S,
                Spectral.cliqueChartVec S t i * Spectral.cliqueChartVec S t j * opBb K b j i
          = ∑ i : Spectral.localSet K, ∑ t ∈ Spectral.orderedTriples S,
              ∑ j : Spectral.localSet K,
                Spectral.cliqueChartVec S t i * Spectral.cliqueChartVec S t j * opBb K b j i :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ t ∈ Spectral.orderedTriples S, ∑ i : Spectral.localSet K,
              ∑ j : Spectral.localSet K,
                Spectral.cliqueChartVec S t i * Spectral.cliqueChartVec S t j * opBb K b j i :=
            Finset.sum_comm
        _ = ∑ t ∈ Spectral.orderedTriples S,
              dotProduct (Spectral.cliqueChartVec S t)
                (opBb K b *ᵥ Spectral.cliqueChartVec S t) := by
            refine Finset.sum_congr rfl fun t _ => ?_
            simp only [dotProduct, Matrix.mulVec]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hBb_symm.apply i j]; ring
    rw [htr]; field_simp [hD_pos.ne', hT_pos.ne']
  rw [htau,
    Finset.sum_congr rfl fun t ht => cliqueChartVec_quad_opBb hq S hS b ht,
    ← Finset.mul_sum, sum_orderedTriples_remPairs_quartetV S hn]
  have hcard_rel : ((Spectral.orderedTriples S).card : ℝ) * ((S.card - 3 : ℕ) : ℝ) =
      ((orderedQuadruples S).card : ℝ) := by
    have hnat : (orderedQuadruples S).card = (Spectral.orderedTriples S).card * (S.card - 3) := by
      have hbij : (orderedQuadruples S).card =
          ∑ t ∈ Spectral.orderedTriples S, (S \ {t.1, t.2.1, t.2.2}).card := by
        rw [← Finset.card_sigma]
        refine Finset.card_bij (fun q _ => ⟨(q.1, q.2.1, q.2.2.1), q.2.2.2⟩) ?_ ?_ ?_
        · intro q hq
          simp only [orderedQuadruples, Spectral.orderedTriples, Finset.mem_sigma,
            Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff, Finset.mem_insert,
            Finset.mem_singleton, not_or] at hq ⊢
          tauto
        · intro q₁ _ q₂ _ h
          have h1 := congrArg Sigma.fst h
          have h2 : q₁.2.2.2 = q₂.2.2.2 := by simpa using (Sigma.mk.inj_iff.mp h).2
          rcases Prod.mk.inj h1 with ⟨e1, h1'⟩
          rcases Prod.mk.inj h1' with ⟨e2, e3⟩
          exact Prod.ext e1 (Prod.ext e2 (Prod.ext e3 h2))
        · intro ⟨t, u⟩ htu
          simp only [Spectral.orderedTriples, orderedQuadruples, Finset.mem_sigma,
            Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff, Finset.mem_insert,
            Finset.mem_singleton, not_or] at htu ⊢
          exact ⟨(t.1, t.2.1, t.2.2, u), by tauto, rfl⟩
      rw [hbij]
      have hconst : ∀ t ∈ Spectral.orderedTriples S,
          (S \ {t.1, t.2.1, t.2.2}).card = S.card - 3 := by
        intro t ht
        have hm := Finset.mem_filter.mp ht
        rcases Finset.mem_product.mp hm.1 with ⟨ht0, h12⟩
        rcases Finset.mem_product.mp h12 with ⟨ht1, ht2⟩
        have hsub : ({t.1, t.2.1, t.2.2} : Finset (Option K)) ⊆ S := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        rw [Finset.card_sdiff_of_subset hsub,
          Finset.card_insert_of_notMem (by simp [hm.2.1, hm.2.2.1]),
          Finset.card_insert_of_notMem (by simp [hm.2.2.2]), Finset.card_singleton]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
    exact_mod_cast hnat.symm
  have hQ_ne : ((orderedQuadruples S).card : ℝ) ≠ 0 := by
    rw [← hcard_rel]
    exact mul_ne_zero hT_pos.ne' (by exact_mod_cast (by omega : S.card - 3 ≠ 0))
  have hsqrt_ne : Real.sqrt (Fintype.card K : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hq_pos)
  have hS3_ne : ((S.card - 3 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : S.card - 3 ≠ 0)
  rw [← hcard_rel]
  field_simp [hT_pos.ne', hS3_ne, hsqrt_ne]

end Identities

section SignRepresentation

section PermPGL

variable {K : Type*} [Field K]

/-- The three reference marks `(∞, 0, 1)` indexed by `Fin 3`. -/
@[expose] def refMark : Fin 3 → Option K
  | ⟨0, _⟩ => none
  | ⟨1, _⟩ => some 0
  | ⟨2, _⟩ => some 1

lemma refMark_injective : Function.Injective (refMark (K := K)) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [refMark, zero_ne_one, one_ne_zero] at h ⊢

/-- The unique element of `PGL₂(K)` permuting `(∞, 0, 1)` by `π ∈ Equiv.Perm (Fin 3)`
(`refMark (π i) ↦ refMark i`, i.e., `g_π (refMark i) = refMark (π i)`). -/
noncomputable def permPGL (π : Equiv.Perm (Fin 3)) : PGL(Fin 2, K) :=
  (Spectral.tripleChart
    (refMark_injective.ne (π.injective.ne (by decide : (0 : Fin 3) ≠ 1)))
    (refMark_injective.ne (π.injective.ne (by decide : (0 : Fin 3) ≠ 2)))
    (refMark_injective.ne (π.injective.ne (by decide : (1 : Fin 3) ≠ 2))))⁻¹

lemma pgl2Act_permPGL (π : Equiv.Perm (Fin 3)) (i : Fin 3) :
    Spectral.pgl2Act (permPGL (K := K) π) (refMark i) = refMark (π i) := by
  have hsp := Spectral.tripleChart_spec
    (refMark_injective (K := K) |>.ne (π.injective.ne (by decide : (0 : Fin 3) ≠ 1)))
    (refMark_injective (K := K) |>.ne (π.injective.ne (by decide : (0 : Fin 3) ≠ 2)))
    (refMark_injective (K := K) |>.ne (π.injective.ne (by decide : (1 : Fin 3) ≠ 2)))
  have hinv : ∀ u v : Option K,
      Spectral.pgl2Act (permPGL (K := K) π)⁻¹ v = u →
      Spectral.pgl2Act (permPGL (K := K) π) u = v := fun u v h => by
    rw [← h, ← Spectral.pgl2Act_mul, mul_inv_cancel, Spectral.pgl2Act_one]
  fin_cases i
  · exact hinv _ _ (by simpa [permPGL, refMark] using hsp.1)
  · exact hinv _ _ (by simpa [permPGL, refMark] using hsp.2.1)
  · exact hinv _ _ (by simpa [permPGL, refMark] using hsp.2.2)

lemma permPGL_mul (π₁ π₂ : Equiv.Perm (Fin 3)) :
    permPGL (K := K) (π₁ * π₂) = permPGL π₁ * permPGL π₂ := by
  refine Spectral.pgl2Act_eq_of_eq_three
    (by simp : (none : Option K) ≠ some 0)
    (by simp : (none : Option K) ≠ some 1)
    (by simp : (some (0 : K) : Option K) ≠ some 1) ?_ ?_ ?_
  · change Spectral.pgl2Act (permPGL (π₁ * π₂)) (refMark 0) =
      Spectral.pgl2Act (permPGL π₁ * permPGL π₂) (refMark 0)
    rw [pgl2Act_permPGL, Spectral.pgl2Act_mul, pgl2Act_permPGL, pgl2Act_permPGL,
      Equiv.Perm.mul_apply]
  · change Spectral.pgl2Act (permPGL (π₁ * π₂)) (refMark 1) =
      Spectral.pgl2Act (permPGL π₁ * permPGL π₂) (refMark 1)
    rw [pgl2Act_permPGL, Spectral.pgl2Act_mul, pgl2Act_permPGL, pgl2Act_permPGL,
      Equiv.Perm.mul_apply]
  · change Spectral.pgl2Act (permPGL (π₁ * π₂)) (refMark 2) =
      Spectral.pgl2Act (permPGL π₁ * permPGL π₂) (refMark 2)
    rw [pgl2Act_permPGL, Spectral.pgl2Act_mul, pgl2Act_permPGL, pgl2Act_permPGL,
      Equiv.Perm.mul_apply]

lemma permPGL_one : permPGL (K := K) 1 = 1 := by
  refine Spectral.pgl2Act_eq_of_eq_three
    (by simp : (none : Option K) ≠ some 0)
    (by simp : (none : Option K) ≠ some 1)
    (by simp : (some (0 : K) : Option K) ≠ some 1) ?_ ?_ ?_
  · simpa [refMark, Spectral.pgl2Act_one] using pgl2Act_permPGL (K := K) 1 0
  · simpa [refMark, Spectral.pgl2Act_one] using pgl2Act_permPGL (K := K) 1 1
  · simpa [refMark, Spectral.pgl2Act_one] using pgl2Act_permPGL (K := K) 1 2

lemma permPGL_inv (π : Equiv.Perm (Fin 3)) : permPGL (K := K) π⁻¹ = (permPGL π)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← permPGL_mul, inv_mul_cancel, permPGL_one]

end PermPGL

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- Every `g_π` preserves `localSet K` (as a subset of `Option K`). -/
lemma permPGL_maps_localSet (hq : Fintype.card K % 4 = 1) (π : Equiv.Perm (Fin 3))
    (x : Spectral.localSet K) :
    ∃ y : Spectral.localSet K, Spectral.pgl2Act (permPGL π) (some x.val) = some y.val := by
  have hxD := (Finset.mem_filter.mp x.property).2
  have hC01 : Spectral.projConfR K (some (0 : K)) (some 1) = 1 := by
    rw [Spectral.projConfR_symm hq, Spectral.projConfR_some_some hq, sub_zero, map_one]; norm_num
  have hC10 : Spectral.projConfR K (some (1 : K)) (some 0) = 1 := by
    rw [Spectral.projConfR_some_some hq, sub_zero, map_one]; norm_num
  have hC_ref : ∀ i j : Fin 3, i ≠ j →
      Spectral.projConfR K (refMark i) (refMark j) = 1 := fun i j hij => by
    fin_cases i <;> fin_cases j <;> simp only [refMark]
    · exact absurd rfl hij
    · exact Spectral.projConfR_none_some hq 0
    · exact Spectral.projConfR_none_some hq 1
    · exact Spectral.projConfR_some_none hq 0
    · exact absurd rfl hij
    · exact hC01
    · exact Spectral.projConfR_some_none hq 1
    · exact hC10
    · exact absurd rfl hij
  have hC_x : ∀ i : Fin 3, Spectral.projConfR K (refMark i) (some x.val) = 1 := fun i => by
    fin_cases i <;> simp only [refMark]
    · exact Spectral.projConfR_none_some hq x.val
    · rw [Spectral.projConfR_symm hq, Spectral.projConfR_some_some hq, sub_zero, hxD.1]; norm_num
    · rw [Spectral.projConfR_symm hq, Spectral.projConfR_some_some hq, hxD.2]; norm_num
  -- `permPGL π` maps `(refMark (π⁻¹ 0), refMark (π⁻¹ 1), refMark (π⁻¹ 2))` to `(∞, 0, 1)`!
  have h01 : refMark (K := K) (π⁻¹ 0) ≠ refMark (π⁻¹ 1) :=
    refMark_injective.ne (π⁻¹.injective.ne (by decide : (0 : Fin 3) ≠ 1))
  have h02 : refMark (K := K) (π⁻¹ 0) ≠ refMark (π⁻¹ 2) :=
    refMark_injective.ne (π⁻¹.injective.ne (by decide : (0 : Fin 3) ≠ 2))
  have h12 : refMark (K := K) (π⁻¹ 1) ≠ refMark (π⁻¹ 2) :=
    refMark_injective.ne (π⁻¹.injective.ne (by decide : (1 : Fin 3) ≠ 2))
  have hloc := Spectral.projConfR_maps_to_localSet hq
    (Spectral.tripleChart_spec h01 h02 h12).1
    (Spectral.tripleChart_spec h01 h02 h12).2.1
    (Spectral.tripleChart_spec h01 h02 h12).2.2
    (hC_ref _ _ (π⁻¹.injective.ne (by decide)))
    (hC_ref _ _ (π⁻¹.injective.ne (by decide)))
    (hC_ref _ _ (π⁻¹.injective.ne (by decide)))
    (hC_x (π⁻¹ 0)) (hC_x (π⁻¹ 1)) (hC_x (π⁻¹ 2))
  rcases hloc with ⟨y, hyD, hgy⟩
  have hgeq : Spectral.tripleChart h01 h02 h12 = permPGL π := by
    refine Spectral.pgl2Act_eq_of_eq_three h01 h02 h12 ?_ ?_ ?_
    · rw [(Spectral.tripleChart_spec h01 h02 h12).1, pgl2Act_permPGL]; simp [refMark]
    · rw [(Spectral.tripleChart_spec h01 h02 h12).2.1, pgl2Act_permPGL]; simp [refMark]
    · rw [(Spectral.tripleChart_spec h01 h02 h12).2.2, pgl2Act_permPGL]; simp [refMark]
  rw [hgeq] at hgy
  exact ⟨⟨y, hyD⟩, hgy⟩

/-- The permutation matrix `R_π` on `localSet K` induced by `permPGL π`. -/
@[expose] noncomputable def permMat (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (π : Equiv.Perm (Fin 3)) : Matrix (Spectral.localSet K) (Spectral.localSet K) ℝ :=
  Matrix.of fun x y => if Spectral.pgl2Act (permPGL π) (some y.val) = some x.val then 1 else 0

/-- The orthogonal projection `P = (1/6) ∑_{π ∈ S₃} sgn(π) R_π` onto the sign representation. -/
@[expose] noncomputable def signProj (K : Type*) [Field K] [Fintype K] [DecidableEq K] :
    Matrix (Spectral.localSet K) (Spectral.localSet K) ℝ :=
  (1 / 6 : ℝ) • ∑ π : Equiv.Perm (Fin 3), ((Equiv.Perm.sign π : ℤ) : ℝ) • permMat K π

lemma permMat_mul (hq : Fintype.card K % 4 = 1) (π₁ π₂ : Equiv.Perm (Fin 3)) :
    permMat K (π₁ * π₂) = permMat K π₁ * permMat K π₂ := by
  ext x y
  simp only [permMat, Matrix.of_apply, Matrix.mul_apply]
  rcases permPGL_maps_localSet hq π₂ y with ⟨z, hz⟩
  rw [Finset.sum_eq_single z]
  · simp only [hz, ↓reduceIte, mul_one, permPGL_mul, Spectral.pgl2Act_mul]
  · intro w _ hwz
    have hne : Spectral.pgl2Act (permPGL π₂) (some y.val) ≠ some w.val := by
      rw [hz]; exact fun h => hwz (Subtype.ext (Option.some_injective _ h).symm)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ z) h

lemma permMat_transpose (π : Equiv.Perm (Fin 3)) : (permMat K π)ᵀ = permMat K π⁻¹ := by
  ext x y
  simp only [Matrix.transpose_apply, permMat, Matrix.of_apply, permPGL_inv]
  have hiff : Spectral.pgl2Act (permPGL π) (some x.val) = some y.val ↔
      Spectral.pgl2Act (permPGL π)⁻¹ (some y.val) = some x.val := by
    constructor
    · intro h; rw [← h, ← Spectral.pgl2Act_mul, inv_mul_cancel, Spectral.pgl2Act_one]
    · intro h; rw [← h, ← Spectral.pgl2Act_mul, mul_inv_cancel, Spectral.pgl2Act_one]
  simp [hiff]

lemma signProj_isSymm : (signProj K).IsSymm := by
  rw [Matrix.IsSymm, signProj, Matrix.transpose_smul, Matrix.transpose_sum]
  congr 1
  refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin 3))) _ _ fun π => ?_
  rw [Matrix.transpose_smul, permMat_transpose]
  simp

lemma signProj_mul_self (hq : Fintype.card K % 4 = 1) :
    signProj K * signProj K = signProj K := by
  rw [signProj, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.sum_mul]
  simp_rw [Matrix.mul_sum]
  have hinner : ∀ π₁ : Equiv.Perm (Fin 3),
      ∑ π₂ : Equiv.Perm (Fin 3),
        (((Equiv.Perm.sign π₁ : ℤ) : ℝ) • permMat K π₁) *
          (((Equiv.Perm.sign π₂ : ℤ) : ℝ) • permMat K π₂) =
      ∑ τ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign τ : ℤ) : ℝ) • permMat K τ := fun π₁ => by
    refine Fintype.sum_equiv (Equiv.mulLeft π₁) _ _ fun π₂ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← permMat_mul hq π₁ π₂]
    congr 1
    change ((Equiv.Perm.sign π₁ : ℤ) : ℝ) * ((Equiv.Perm.sign π₂ : ℤ) : ℝ) =
      ((Equiv.Perm.sign (π₁ * π₂) : ℤ) : ℝ)
    simp only [map_mul, Units.val_mul, Int.cast_mul]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [show Nat.factorial 3 = 6 by rfl, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  norm_num

end SignRepresentation

end Paley.Quartet

end
