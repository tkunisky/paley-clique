/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.Projectivization.Action
public import Mathlib.LinearAlgebra.Projectivization.Cardinality

import Mathlib.Data.Fintype.Card
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Projective Line Charts and Affine Möbius Reduction

Implements the chart-change and 3-point uniqueness setup for Theorem 1.3 (`thm:rich`):
- `pgl2_eq_of_smul_eq_three`: three-point uniqueness of `PGL₂(K)` on `ℙ¹(K)`.
- `small_k_rich_bound`: the trivial `|S|^6` bound on `k`-rich projectivities (`k ≥ 3`).
- `affineMobius` and `chart_reduction`: embedding `𝔽_p ↪ AlgebraicClosure (ZMod p)` and
 changing source and target charts so every input pair is finite and every `k`-rich projectivity
 takes the unique affine Möbius form `Y = a + b / (X - c)` with `b ≠ 0`.
-/

open scoped LinearAlgebra.Projectivization MatrixGroups Pointwise

public section

namespace Paley.Incidence

section ProjectiveCharts

variable {K : Type*} [Field K]

/-- The point at infinity `[1 : 0]` in `ℙ¹(K)`. -/
def inftyPt (K : Type*) [Field K] : ℙ K (Fin 2 → K) :=
  Projectivization.mk K ![1, 0] (by
    intro h
    have := congrFun h 0
    simp at this)

/-- The affine point `[u : 1]` in `ℙ¹(K)`. -/
def affinePt (u : K) : ℙ K (Fin 2 → K) :=
  Projectivization.mk K ![u, 1] (by
    intro h
    have := congrFun h 1
    simp at this)

lemma affinePt_ne_inftyPt (u : K) : affinePt u ≠ inftyPt K := by
  intro h
  rw [affinePt, inftyPt, Projectivization.mk_eq_mk_iff] at h
  rcases h with ⟨c, hc⟩
  have h1 := congrFun hc 1
  simp at h1

lemma affinePt_injective : Function.Injective (affinePt (K := K)) := by
  intro u v h
  rw [affinePt, affinePt, Projectivization.mk_eq_mk_iff] at h
  rcases h with ⟨c, hc⟩
  have h1 : (c : K) = 1 := by
    have := congrFun hc 1
    simpa [Units.smul_def] using this
  have h0 := congrFun hc 0
  simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, Matrix.cons_val_zero, h1, one_mul] at h0
  exact h0.symm

lemma eq_inftyPt_or_exists_affinePt (x : ℙ K (Fin 2 → K)) :
    x = inftyPt K ∨ ∃ u : K, x = affinePt u := by
  induction x using Projectivization.ind with
  | h v hv =>
    by_cases h1 : v 1 = 0
    · left
      have h0 : v 0 ≠ 0 := by
        intro h0
        apply hv
        ext i
        fin_cases i <;> simp [h0, h1]
      rw [inftyPt, Projectivization.mk_eq_mk_iff]
      refine ⟨Units.mk0 (v 0) h0, ?_⟩
      ext i
      fin_cases i <;> simp [Units.smul_def, h1]
    · right
      refine ⟨v 0 / v 1, ?_⟩
      rw [affinePt, Projectivization.mk_eq_mk_iff]
      refine ⟨Units.mk0 (v 1) h1, ?_⟩
      ext i
      fin_cases i
      · simp [Units.smul_def, mul_div_cancel₀ _ h1]
      · simp [Units.smul_def]

/-- A `2 × 2` projectivity fixing `[1:0]`, `[0:1]`, `[1:1]` in `ℙ¹(K)` is the identity. -/
private lemma pgl2_eq_one_of_fixes_std {g : PGL(Fin 2, K)}
    (hinf : g • inftyPt K = inftyPt K)
    (h0 : g • affinePt (0 : K) = affinePt (0 : K))
    (h1 : g • affinePt (1 : K) = affinePt (1 : K)) : g = 1 := by
  induction g using Matrix.ProjGenLinGroup.induction_on with
  | mk A =>
    rw [Matrix.ProjGenLinGroup.mk_eq_one]
    rw [inftyPt, Projectivization.PGL.mk_smul_mk, Projectivization.mk_eq_mk_iff] at hinf
    rcases hinf with ⟨cinf, hcinf⟩
    have hA10 : A.val 1 0 = 0 := by
      have := congrFun hcinf 1
      have h10 : (cinf : K) * 0 = A.val 1 0 * 1 + A.val 1 1 * 0 := by
        simpa [Units.smul_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
      linear_combination -h10
    rw [affinePt, Projectivization.PGL.mk_smul_mk, Projectivization.mk_eq_mk_iff] at h0
    rcases h0 with ⟨c0, hc0⟩
    have hA01 : A.val 0 1 = 0 := by
      have := congrFun hc0 0
      have h01 : (c0 : K) * 0 = A.val 0 0 * 0 + A.val 0 1 * 1 := by
        simpa [Units.smul_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
      linear_combination -h01
    rw [affinePt, Projectivization.PGL.mk_smul_mk, Projectivization.mk_eq_mk_iff] at h1
    rcases h1 with ⟨c1, hc1⟩
    have hA00 : A.val 0 0 = (c1 : K) := by
      have := congrFun hc1 0
      have h00 : (c1 : K) * 1 = A.val 0 0 * 1 + A.val 0 1 * 1 := by
        simpa [Units.smul_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
      rw [hA01] at h00
      linear_combination -h00
    have hA11 : A.val 1 1 = (c1 : K) := by
      have := congrFun hc1 1
      have h11 : (c1 : K) * 1 = A.val 1 0 * 1 + A.val 1 1 * 1 := by
        simpa [Units.smul_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
      rw [hA10] at h11
      linear_combination -h11
    have hAeq : A = Matrix.GeneralLinearGroup.scalar (Fin 2) c1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.GeneralLinearGroup.scalar, hA00, hA01, hA10, hA11]
    rw [hAeq, Subgroup.mem_center_iff]
    intro B
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.GeneralLinearGroup.scalar, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

/-- Given three distinct points in `ℙ¹(K)`, there exists `h ∈ PGL₂(K)` mapping them to
`[1:0]`, `[0:1]`, `[1:1]`. -/
lemma exists_pgl2_map_three {x₁ x₂ x₃ : ℙ K (Fin 2 → K)}
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃) :
    ∃ h : PGL(Fin 2, K), h • x₁ = inftyPt K ∧ h • x₂ = affinePt 0 ∧ h • x₃ = affinePt 1 := by
  induction x₁ using Projectivization.ind with
  | h v₁ hv₁ =>
    induction x₂ using Projectivization.ind with
    | h v₂ hv₂ =>
      induction x₃ using Projectivization.ind with
      | h v₃ hv₃ =>
        have hdet : ∀ (a b : Fin 2 → K) (ha : a ≠ 0) (hb : b ≠ 0),
            Projectivization.mk K a ha ≠ Projectivization.mk K b hb →
            a 0 * b 1 - a 1 * b 0 ≠ 0 := by
          intro a b ha hb hne h0
          apply hne
          rw [Projectivization.mk_eq_mk_iff]
          by_cases hb1 : b 1 = 0
          · have hb0 : b 0 ≠ 0 := fun hb0 => hb (by ext i; fin_cases i <;> simp [hb0, hb1])
            have ha1 : a 1 = 0 := by
              have : a 1 * b 0 = 0 := by
                rw [hb1, mul_zero, zero_sub, neg_eq_zero] at h0
                exact h0
              exact (mul_eq_zero.mp this).resolve_right hb0
            have ha0 : a 0 ≠ 0 := fun ha0 => ha (by ext i; fin_cases i <;> simp [ha0, ha1])
            refine ⟨Units.mk0 (a 0 / b 0) (div_ne_zero ha0 hb0), ?_⟩
            ext i; fin_cases i
            · simp [Units.smul_def, div_mul_cancel₀ _ hb0]
            · simp [hb1, ha1]
          · have ha1 : a 1 ≠ 0 := by
              intro ha1
              have : a 0 * b 1 = 0 := by rw [ha1, zero_mul, sub_zero] at h0; exact h0
              have ha0 : a 0 = 0 := (mul_eq_zero.mp this).resolve_right hb1
              exact ha (by ext i; fin_cases i <;> simp [ha0, ha1])
            refine ⟨Units.mk0 (a 1 / b 1) (div_ne_zero ha1 hb1), ?_⟩
            ext i; fin_cases i
            · simp only [Fin.zero_eta, Pi.smul_apply, Units.smul_def, smul_eq_mul, Units.val_mk0]
              have hmul : a 1 / b 1 * b 0 = (a 1 * b 0) / b 1 := by ring
              rw [hmul, div_eq_iff hb1]
              linear_combination -h0
            · simp [Fin.mk_one, Units.smul_def, div_mul_cancel₀ _ hb1]
        have hd12 : v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 ≠ 0 := hdet v₁ v₂ hv₁ hv₂ h12
        have hd32 : v₃ 0 * v₂ 1 - v₃ 1 * v₂ 0 ≠ 0 := hdet v₃ v₂ hv₃ hv₂ h23.symm
        have hd13 : v₁ 0 * v₃ 1 - v₁ 1 * v₃ 0 ≠ 0 := hdet v₁ v₃ hv₁ hv₃ h13
        let α : K := (v₃ 0 * v₂ 1 - v₃ 1 * v₂ 0) / (v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0)
        let β : K := (v₁ 0 * v₃ 1 - v₁ 1 * v₃ 0) / (v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0)
        have hα : α ≠ 0 := div_ne_zero hd32 hd12
        have hβ : β ≠ 0 := div_ne_zero hd13 hd12
        let M : Matrix (Fin 2) (Fin 2) K :=
          Matrix.of ![![α * v₁ 0, β * v₂ 0], ![α * v₁ 1, β * v₂ 1]]
        have hMdet : M.det ≠ 0 := by
          rw [Matrix.det_fin_two]
          simp only [M, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
          have : α * v₁ 0 * (β * v₂ 1) - β * v₂ 0 * (α * v₁ 1) =
              α * β * (v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0) := by ring
          rw [this]
          exact mul_ne_zero (mul_ne_zero hα hβ) hd12
        let G : GL (Fin 2) K := Matrix.GeneralLinearGroup.mkOfDetNeZero M hMdet
        have hGval : (G : Matrix (Fin 2) (Fin 2) K) = M := rfl
        refine ⟨(Matrix.ProjGenLinGroup.mk G)⁻¹, ?_, ?_, ?_⟩
        · rw [inv_smul_eq_iff, inftyPt, Projectivization.PGL.mk_smul_mk,
            Projectivization.mk_eq_mk_iff]
          refine ⟨Units.mk0 α⁻¹ (inv_ne_zero hα), ?_⟩
          ext i; fin_cases i
          · change α⁻¹ * Matrix.mulVec M ![1, 0] 0 = v₁ 0
            simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two, inv_mul_cancel_left₀ hα]
          · change α⁻¹ * Matrix.mulVec M ![1, 0] 1 = v₁ 1
            simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two, inv_mul_cancel_left₀ hα]
        · rw [inv_smul_eq_iff, affinePt, Projectivization.PGL.mk_smul_mk,
            Projectivization.mk_eq_mk_iff]
          refine ⟨Units.mk0 β⁻¹ (inv_ne_zero hβ), ?_⟩
          ext i; fin_cases i
          · change β⁻¹ * Matrix.mulVec M ![0, 1] 0 = v₂ 0
            simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two, inv_mul_cancel_left₀ hβ]
          · change β⁻¹ * Matrix.mulVec M ![0, 1] 1 = v₂ 1
            simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two, inv_mul_cancel_left₀ hβ]
        · rw [inv_smul_eq_iff, affinePt, Projectivization.PGL.mk_smul_mk,
            Projectivization.mk_eq_mk_iff]
          refine ⟨1, ?_⟩
          ext i; fin_cases i
          · have h0 : v₃ 0 = α * v₁ 0 + β * v₂ 0 := by
              simp only [α, β]
              rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hd12]
              ring
            simpa [Fin.zero_eta, Units.smul_def, Matrix.GeneralLinearGroup.smul_def, hGval, M,
              Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0.symm
          · have h1 : v₃ 1 = α * v₁ 1 + β * v₂ 1 := by
              simp only [α, β]
              rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hd12]
              ring
            simpa [Fin.mk_one, Units.smul_def, Matrix.GeneralLinearGroup.smul_def, hGval, M,
              Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h1.symm

/-- Three-point uniqueness of `PGL₂(K)` acting on `ℙ¹(K)`. -/
theorem pgl2_eq_of_smul_eq_three {g₁ g₂ : PGL(Fin 2, K)} {x₁ x₂ x₃ : ℙ K (Fin 2 → K)}
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃)
    (heq1 : g₁ • x₁ = g₂ • x₁) (heq2 : g₁ • x₂ = g₂ • x₂) (heq3 : g₁ • x₃ = g₂ • x₃) :
    g₁ = g₂ := by
  obtain ⟨h, h1, h2, h3⟩ := exists_pgl2_map_three h12 h13 h23
  have hfix : h * (g₂⁻¹ * g₁) * h⁻¹ = 1 := by
    apply pgl2_eq_one_of_fixes_std
    · rw [← h1, mul_smul, mul_smul, inv_smul_smul, mul_smul, heq1, inv_smul_smul]
    · rw [← h2, mul_smul, mul_smul, inv_smul_smul, mul_smul, heq2, inv_smul_smul]
    · rw [← h3, mul_smul, mul_smul, inv_smul_smul, mul_smul, heq3, inv_smul_smul]
  have hprod : g₂⁻¹ * g₁ = 1 := by
    have := congrArg (fun x => h⁻¹ * x * h) hfix
    simpa [mul_assoc] using this
  exact (eq_of_inv_mul_eq_one hprod).symm

/-- For any point `x₀ ∈ ℙ¹(K)`, there exists `h ∈ PGL₂(K)` mapping `x₀` to `∞`. -/
lemma exists_pgl2_smul_eq_infty (x₀ : ℙ K (Fin 2 → K)) :
    ∃ h : PGL(Fin 2, K), h • x₀ = inftyPt K := by
  rcases eq_inftyPt_or_exists_affinePt x₀ with rfl | ⟨u, rfl⟩
  · exact ⟨1, one_smul _ _⟩
  · let M : Matrix (Fin 2) (Fin 2) K := Matrix.of ![![0, 1], ![1, -u]]
    have hdet : M.det ≠ 0 := by
      rw [Matrix.det_fin_two]
      simp [M]
    refine ⟨Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.mkOfDetNeZero M hdet), ?_⟩
    rw [affinePt, inftyPt, Projectivization.PGL.mk_smul_mk, Projectivization.mk_eq_mk_iff]
    refine ⟨1, ?_⟩
    ext i; fin_cases i <;>
      simp [Units.smul_def, M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The affine Möbius projectivity `X ↦ a + b / (X - c)` with `b ≠ 0`, represented by the
matrix `[[a, b - a * c], [1, -c]]`. -/
noncomputable def affineMobius (a b c : K) (hb : b ≠ 0) : PGL(Fin 2, K) :=
  Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.mkOfDetNeZero
    (Matrix.of ![![a, b - a * c], ![1, -c]]) (by
      rw [Matrix.det_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      have : a * -c - (b - a * c) * 1 = -b := by ring
      rw [this]
      exact neg_ne_zero.mpr hb))

lemma affineMobius_injective {a₁ b₁ c₁ a₂ b₂ c₂ : K} {hb₁ : b₁ ≠ 0} {hb₂ : b₂ ≠ 0}
    (h : affineMobius a₁ b₁ c₁ hb₁ = affineMobius a₂ b₂ c₂ hb₂) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  rw [affineMobius, affineMobius, Matrix.ProjGenLinGroup.mk_eq_mk_iff] at h
  rcases h with ⟨u, hu⟩
  have hmat := congrArg (fun (g : GL (Fin 2) K) => g.val) hu
  have hu1 : (u : K) = 1 := by
    have := congrFun (congrFun hmat 1) 0
    have hu_eq : u = 1 := by simpa [Matrix.GeneralLinearGroup.scalar] using this
    exact congrArg Units.val hu_eq
  have h00 : a₁ = a₂ := by
    have := congrFun (congrFun hmat 0) 0
    simpa [Matrix.GeneralLinearGroup.scalar, hu1] using this
  have h11 : -c₁ = -c₂ := by
    have := congrFun (congrFun hmat 1) 1
    simpa [Matrix.GeneralLinearGroup.scalar, hu1] using this
  have hc : c₁ = c₂ := neg_inj.mp h11
  have h01 : b₁ - a₁ * c₁ = b₂ - a₂ * c₂ := by
    have := congrFun (congrFun hmat 0) 1
    simpa [Matrix.GeneralLinearGroup.scalar, hu1] using this
  have hb : b₁ = b₂ := by
    rw [h00, hc] at h01
    linear_combination h01
  exact ⟨h00, hb, hc⟩

lemma exists_affineMobius_of_smul_infty_ne {g : PGL(Fin 2, K)}
    (hg : g • inftyPt K ≠ inftyPt K) :
    ∃ (a b c : K) (hb : b ≠ 0), g = affineMobius a b c hb := by
  induction g using Matrix.ProjGenLinGroup.induction_on with
  | mk A =>
    have hA10 : A.val 1 0 ≠ 0 := by
      intro h0
      apply hg
      rw [inftyPt, Projectivization.PGL.mk_smul_mk, Projectivization.mk_eq_mk_iff]
      have hA00 : A.val 0 0 ≠ 0 := by
        intro h00
        have hdet : A.val.det = 0 := by
          rw [Matrix.det_fin_two, h00, h0]
          ring
        exact A.det.ne_zero (by simpa [Matrix.GeneralLinearGroup.val_det_apply] using hdet)
      refine ⟨Units.mk0 (A.val 0 0) hA00, ?_⟩
      ext i; fin_cases i <;>
        simp [Units.smul_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h0]
    let r : K := A.val 1 0
    let a : K := A.val 0 0 / r
    let c : K := -(A.val 1 1 / r)
    let b : K := A.val 0 1 / r + a * c
    have hb : b ≠ 0 := by
      intro hb0
      have hdet : A.val.det = -r ^ 2 * b := by
        rw [Matrix.det_fin_two]
        simp only [a, b, c, r]
        field_simp [hA10]
        ring
      rw [hb0, mul_zero] at hdet
      exact A.det.ne_zero (by simpa [Matrix.GeneralLinearGroup.val_det_apply] using hdet)
    refine ⟨a, b, c, hb, ?_⟩
    rw [affineMobius, Matrix.ProjGenLinGroup.mk_eq_mk_iff]
    refine ⟨Units.mk0 r⁻¹ (inv_ne_zero hA10), ?_⟩
    ext i j
    fin_cases i <;> fin_cases j
    · change (A.val * Matrix.diagonal (fun _ : Fin 2 => r⁻¹)) 0 0 = a
      simp only [Matrix.mul_diagonal, a, r, div_eq_mul_inv]
    · change (A.val * Matrix.diagonal (fun _ : Fin 2 => r⁻¹)) 0 1 = b - a * c
      simp only [Matrix.mul_diagonal, a, b, c, r]
      field_simp [hA10]
      ring
    · change (A.val * Matrix.diagonal (fun _ : Fin 2 => r⁻¹)) 1 0 = 1
      simp only [Matrix.mul_diagonal, r]
      exact mul_inv_cancel₀ hA10
    · change (A.val * Matrix.diagonal (fun _ : Fin 2 => r⁻¹)) 1 1 = -c
      simp only [Matrix.mul_diagonal, c, r, neg_neg, div_eq_mul_inv]

lemma affineMobius_smul_affinePt_iff (a b c : K) (hb : b ≠ 0) (u v : K) :
    affineMobius a b c hb • affinePt u = affinePt v ↔ u ≠ c ∧ (v - a) * (u - c) = b := by
  let M : Matrix (Fin 2) (Fin 2) K := Matrix.of ![![a, b - a * c], ![1, -c]]
  have hMval : ((Matrix.GeneralLinearGroup.mkOfDetNeZero M (by
      rw [Matrix.det_fin_two]
      simp only [M, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      have : a * -c - (b - a * c) * 1 = -b := by ring
      rw [this]; exact neg_ne_zero.mpr hb) : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) = M := rfl
  rw [affineMobius, affinePt, affinePt, Projectivization.PGL.mk_smul_mk,
    Projectivization.mk_eq_mk_iff]
  constructor
  · rintro ⟨t, ht⟩
    have h1 : (t : K) = u - c := by
      have := congrFun ht 1
      have h1' : (t : K) * 1 = 1 * u + -c * 1 := by
        simpa [Pi.smul_apply, Units.smul_def, smul_eq_mul, Matrix.GeneralLinearGroup.smul_def,
          hMval, M, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
      linear_combination h1'
    have huc : u ≠ c := sub_ne_zero.mp (h1 ▸ t.ne_zero)
    have h0 : (t : K) * v = a * u + (b - a * c) * 1 := by
      have := congrFun ht 0
      simpa [Pi.smul_apply, Units.smul_def, smul_eq_mul, Matrix.GeneralLinearGroup.smul_def,
        hMval, M, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
    refine ⟨huc, ?_⟩
    rw [h1] at h0
    linear_combination h0
  · rintro ⟨huc, heq⟩
    refine ⟨Units.mk0 (u - c) (sub_ne_zero.mpr huc), ?_⟩
    ext i; fin_cases i
    · have h0 : (u - c) * v = a * u + (b - a * c) * 1 := by linear_combination heq
      simpa [Fin.zero_eta, Units.smul_def, Matrix.GeneralLinearGroup.smul_def, hMval, M,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0
    · have h1 : (u - c) * 1 = 1 * u + -c * 1 := by ring
      simpa [Fin.mk_one, Units.smul_def, Matrix.GeneralLinearGroup.smul_def, hMval, M,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h1

/-- Trivial `|S|^6` bound on `k`-rich projectivities for any `k ≥ 3`, by 3-point uniqueness. -/
theorem small_k_rich_bound (p : ℕ) [Fact p.Prime] (S : Set (ℙ (ZMod p) (Fin 2 → ZMod p)))
    {k : ℕ} (hk : 3 ≤ k) :
    ({g : PGL(Fin 2, ZMod p) | k ≤ (S ∩ g • S).ncard}.ncard : ℝ) ≤ (S.ncard : ℝ) ^ 6 := by
  classical
  have : Finite (PGL(Fin 2, ZMod p)) :=
    Finite.of_surjective _ Matrix.ProjGenLinGroup.mk_surjective
  let Gset : Set (PGL(Fin 2, ZMod p)) := {g | k ≤ (S ∩ g • S).ncard}
  have hSfin : S.Finite := Set.toFinite S
  have hpick : ∀ g : Gset, ∃ t : (Fin 3 → S) × (Fin 3 → S),
      Function.Injective t.1 ∧
        ∀ i : Fin 3, g.val • (t.1 i : ℙ (ZMod p) (Fin 2 → ZMod p)) = t.2 i := by
    intro g
    have hcard : 3 ≤ (S ∩ g.val • S).ncard := le_trans hk g.property
    have hfin : (S ∩ g.val • S).Finite := Set.toFinite _
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq (s := hfin.toFinset) (n := 3)
      (by rwa [Set.ncard_eq_toFinset_card _ hfin] at hcard)
    have heq : Fintype.card T = 3 := by simpa using hTcard
    let e : Fin 3 ≃ T := (Fintype.equivFinOfCardEq heq).symm
    have hmem : ∀ i : Fin 3, (e i : ℙ (ZMod p) (Fin 2 → ZMod p)) ∈ S ∧
        g.val⁻¹ • (e i : ℙ (ZMod p) (Fin 2 → ZMod p)) ∈ S := by
      intro i
      have hTi : (e i : ℙ (ZMod p) (Fin 2 → ZMod p)) ∈ S ∩ g.val • S :=
        (Set.Finite.mem_toFinset hfin).mp (hTsub (e i).property)
      refine ⟨hTi.1, ?_⟩
      rcases hTi.2 with ⟨x, hxS, hgx⟩
      simpa [← hgx] using hxS
    refine ⟨(fun i => ⟨g.val⁻¹ • (e i : ℙ (ZMod p) (Fin 2 → ZMod p)), (hmem i).2⟩,
            fun i => ⟨(e i : ℙ (ZMod p) (Fin 2 → ZMod p)), (hmem i).1⟩), ?_, ?_⟩
    · intro i j hij
      have hij' : g.val⁻¹ • (e i : ℙ (ZMod p) (Fin 2 → ZMod p)) =
          g.val⁻¹ • (e j : ℙ (ZMod p) (Fin 2 → ZMod p)) := congrArg Subtype.val hij
      have := MulAction.injective g.val⁻¹ hij'
      exact e.injective (Subtype.ext this)
    · intro i
      simp
  choose f hf_inj hf_eq using hpick
  have hf_glob : Function.Injective f := by
    intro g₁ g₂ hfg
    apply Subtype.ext
    have h12 : ((f g₁).1 0 : ℙ (ZMod p) (Fin 2 → ZMod p)) ≠ (f g₁).1 1 :=
      fun h => absurd (hf_inj g₁ (Subtype.ext h)) (by decide)
    have h13 : ((f g₁).1 0 : ℙ (ZMod p) (Fin 2 → ZMod p)) ≠ (f g₁).1 2 :=
      fun h => absurd (hf_inj g₁ (Subtype.ext h)) (by decide)
    have h23 : ((f g₁).1 1 : ℙ (ZMod p) (Fin 2 → ZMod p)) ≠ (f g₁).1 2 :=
      fun h => absurd (hf_inj g₁ (Subtype.ext h)) (by decide)
    refine pgl2_eq_of_smul_eq_three h12 h13 h23 ?_ ?_ ?_
    · rw [hf_eq g₁ 0, hfg, hf_eq g₂ 0]
    · rw [hf_eq g₁ 1, hfg, hf_eq g₂ 1]
    · rw [hf_eq g₁ 2, hfg, hf_eq g₂ 2]
  let _ : Fintype Gset := Fintype.ofFinite Gset
  let _ : Fintype S := hSfin.fintype
  have hle : Fintype.card Gset ≤ Fintype.card ((Fin 3 → S) × (Fin 3 → S)) :=
    Fintype.card_le_of_injective f hf_glob
  have hcard_rhs : Fintype.card ((Fin 3 → S) × (Fin 3 → S)) = (Fintype.card S) ^ 6 := by
    simp [Fintype.card_prod, Fintype.card_fin]
    ring
  have hncard_G : Gset.ncard = Fintype.card Gset := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  have hncard_S : S.ncard = Fintype.card S := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  have hnat : Gset.ncard ≤ S.ncard ^ 6 := by
    rw [hncard_G, hncard_S, ← hcard_rhs]
    exact hle
  exact_mod_cast hnat

/-- Semilinear map `(Fin 2 → F) →ₛₗ[φ] (Fin 2 → K)` induced by a ring hom `φ : F →+* K`. -/
def vecMap {F K : Type*} [Field F] [Field K] (φ : F →+* K) : (Fin 2 → F) →ₛₗ[φ] (Fin 2 → K) where
  toFun v i := φ (v i)
  map_add' _ _ := by ext i; simp
  map_smul' r v := by ext i; simp

/-- Map `ℙ¹(F) → ℙ¹(K)` induced by a field hom `φ : F →+* K`. -/
def projMap {F K : Type*} [Field F] [Field K] (φ : F →+* K) :
    ℙ F (Fin 2 → F) → ℙ K (Fin 2 → K) :=
  Projectivization.map (vecMap φ) (by
    intro v w hvw
    ext i
    exact φ.injective (congrFun hvw i))

lemma projMap_injective {F K : Type*} [Field F] [Field K] (φ : F →+* K) :
    Function.Injective (projMap φ) := by
  intro x y hxy
  induction x using Projectivization.ind with
  | h v hv =>
    induction y using Projectivization.ind with
    | h w hw =>
      have hv' : vecMap φ v ≠ 0 := by
        intro h0; exact hv (by ext i; exact φ.injective (by simpa [vecMap] using congrFun h0 i))
      have hw' : vecMap φ w ≠ 0 := by
        intro h0; exact hw (by ext i; exact φ.injective (by simpa [vecMap] using congrFun h0 i))
      have hxy' : Projectivization.mk K (vecMap φ v) hv' =
          Projectivization.mk K (vecMap φ w) hw' := hxy
      rw [Projectivization.mk_eq_mk_iff] at hxy'
      rw [Projectivization.mk_eq_mk_iff]
      rcases hxy' with ⟨c, hc⟩
      by_cases hw0 : w 0 = 0
      · have hw1 : w 1 ≠ 0 := fun h1 => hw (by ext i; fin_cases i <;> simp [hw0, h1])
        have hv0 : v 0 = 0 := by
          have := congrFun hc 0
          simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, vecMap, LinearMap.coe_mk,
            AddHom.coe_mk, hw0, map_zero, mul_zero] at this
          exact φ.injective (by simpa using this.symm)
        have hv1 : v 1 ≠ 0 := fun h1 => hv (by ext i; fin_cases i <;> simp [hv0, h1])
        refine ⟨Units.mk0 (v 1 / w 1) (div_ne_zero hv1 hw1), ?_⟩
        ext i; fin_cases i
        · simp [hv0, hw0]
        · simp [Units.smul_def, div_mul_cancel₀ _ hw1]
      · have h0 := congrFun hc 0
        have h1 := congrFun hc 1
        simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, vecMap, LinearMap.coe_mk,
          AddHom.coe_mk] at h0 h1
        have hrel : v 1 * w 0 = v 0 * w 1 := by
          apply φ.injective
          simp only [map_mul]
          rw [← h0, ← h1]
          ring
        have hv0 : v 0 ≠ 0 := by
          intro hv0
          have hv1 : v 1 = 0 := by
            rw [hv0, zero_mul] at hrel
            exact (mul_eq_zero.mp hrel).resolve_right hw0
          exact hv (by ext i; fin_cases i <;> simp [hv0, hv1])
        refine ⟨Units.mk0 (v 0 / w 0) (div_ne_zero hv0 hw0), ?_⟩
        ext i; fin_cases i
        · simp [Fin.zero_eta, Units.smul_def, div_mul_cancel₀ _ hw0]
        · simp only [Fin.mk_one, Pi.smul_apply, Units.smul_def, smul_eq_mul, Units.val_mk0]
          have hmul : v 0 / w 0 * w 1 = (v 0 * w 1) / w 0 := by ring
          rw [hmul, div_eq_iff hw0]
          linear_combination -hrel

lemma pgl2_map_injective {F K : Type*} [Field F] [Field K] (φ : F →+* K) :
    Function.Injective (Matrix.ProjGenLinGroup.map (n := Fin 2) φ) := by
  intro g₁ g₂ h
  induction g₁ using Matrix.ProjGenLinGroup.induction_on with
  | mk A =>
    induction g₂ using Matrix.ProjGenLinGroup.induction_on with
    | mk B =>
      simp only [Matrix.ProjGenLinGroup.map_mk, Matrix.ProjGenLinGroup.mk_eq_mk_iff] at h ⊢
      rcases h with ⟨u, hu⟩
      have hBne : ∃ i j : Fin 2, B.val i j ≠ 0 := by
        by_contra hall
        push Not at hall
        have hB0 : B.val = 0 := by ext i j; exact hall i j
        have hdet : B.val.det = 0 := by rw [hB0]; simp
        exact B.det.ne_zero (by simpa [Matrix.GeneralLinearGroup.val_det_apply] using hdet)
      rcases hBne with ⟨i₀, j₀, hBij⟩
      have hmat := congrArg (fun (g : GL (Fin 2) K) => g.val) hu
      have hAij_eq : (u : K) * φ (A.val i₀ j₀) = φ (B.val i₀ j₀) := by
        have := congrFun (congrFun hmat i₀) j₀
        simpa [Matrix.GeneralLinearGroup.scalar, Matrix.GeneralLinearGroup.map, mul_comm] using this
      have hAij_ne : A.val i₀ j₀ ≠ 0 := by
        intro h0
        rw [h0, map_zero, mul_zero] at hAij_eq
        exact hBij (φ.injective (by simpa using hAij_eq.symm))
      let t : Fˣ := Units.mk0 (B.val i₀ j₀ / A.val i₀ j₀) (div_ne_zero hBij hAij_ne)
      have htu : φ (t : F) = (u : K) := by
        have hAφ : φ (A.val i₀ j₀) ≠ 0 := fun h0 => hAij_ne (φ.injective (by simpa using h0))
        simp only [t, Units.val_mk0, map_div₀]
        exact (div_eq_iff hAφ).mpr hAij_eq.symm
      refine ⟨t, ?_⟩
      ext i j
      apply φ.injective
      have := congrFun (congrFun hmat i) j
      simpa [Matrix.GeneralLinearGroup.scalar, Matrix.GeneralLinearGroup.map, htu, map_mul,
        mul_comm] using this

lemma projMap_pgl2_smul {F K : Type*} [Field F] [Field K] (φ : F →+* K)
    (g : PGL(Fin 2, F)) (x : ℙ F (Fin 2 → F)) :
    projMap φ (g • x) = Matrix.ProjGenLinGroup.map φ g • projMap φ x := by
  induction g using Matrix.ProjGenLinGroup.induction_on with
  | mk A =>
    induction x using Projectivization.ind with
    | h v hv =>
      rw [Matrix.ProjGenLinGroup.map_mk, Projectivization.PGL.mk_smul_mk]
      have hv1 : vecMap φ (A • v) ≠ 0 := by
        intro h0
        have hAv : A • v = 0 := by
          ext i; exact φ.injective (by simpa [vecMap] using congrFun h0 i)
        have h0v : v = 0 := MulAction.injective A (hAv.trans (smul_zero A).symm)
        exact hv h0v
      have hv2 : vecMap φ v ≠ 0 := by
        intro h0; exact hv (by ext i; exact φ.injective (by simpa [vecMap] using congrFun h0 i))
      change Projectivization.mk K (vecMap φ (A • v)) hv1 =
        Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map φ A) •
          Projectivization.mk K (vecMap φ v) hv2
      rw [Projectivization.PGL.mk_smul_mk, Projectivization.mk_eq_mk_iff]
      refine ⟨1, ?_⟩
      ext i
      rw [one_smul]
      change ((A.val.map φ).mulVec (fun j => φ (v j))) i = φ ((A.val.mulVec v) i)
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, map_add, map_mul]

open Classical in
/-- Chart reduction : over `K = AlgebraicClosure (ZMod p)`, every finite
set `S ⊆ ℙ¹(𝔽_p)` and its `k`-rich projectivities inject into an affine grid `S₁ × S₂ ⊆ K × K`
and affine Möbius triples `(a, b, c)` with `b ≠ 0` and at least `k` matches. -/
theorem chart_reduction (p : ℕ) [Fact p.Prime] (S : Set (ℙ (ZMod p) (Fin 2 → ZMod p)))
    (k : ℕ) :
    let K := AlgebraicClosure (ZMod p)
    ∃ (S₁ S₂ : Finset K),
      S₁.card = S.ncard ∧ S₂.card = S.ncard ∧
      ∃ f : {g : PGL(Fin 2, ZMod p) | k ≤ (S ∩ g • S).ncard} → K × K × K,
        Function.Injective f ∧
        ∀ g, (f g).2.1 ≠ 0 ∧
          k ≤ ((S₁ ×ˢ S₂).filter (fun uv : K × K =>
            uv.1 ≠ (f g).2.2 ∧ (uv.2 - (f g).1) * (uv.1 - (f g).2.2) = (f g).2.1)).card := by
  classical
  intro K
  let φ : ZMod p →+* K := algebraMap (ZMod p) K
  let Gset : Set (PGL(Fin 2, ZMod p)) := {g | k ≤ (S ∩ g • S).ncard}
  have : Finite (PGL(Fin 2, ZMod p)) :=
    Finite.of_surjective _ Matrix.ProjGenLinGroup.mk_surjective
  have hSfin : S.Finite := Set.toFinite S
  have hGfin : Gset.Finite := Set.toFinite Gset
  let SK : Set (ℙ K (Fin 2 → K)) := projMap φ '' S
  have hSKfin : SK.Finite := hSfin.image _
  have hinf1 : ∃ inf1 : ℙ K (Fin 2 → K), inf1 ∉ SK := by
    by_contra hall
    push Not at hall
    have : Infinite (ℙ K (Fin 2 → K)) :=
      Infinite.of_injective (affinePt (K := K)) affinePt_injective
    exact Set.infinite_univ (hSKfin.subset (fun x _ => hall x))
  rcases hinf1 with ⟨inf1, hinf1_not⟩
  let bad2 : Set (ℙ K (Fin 2 → K)) :=
    SK ∪ (fun g : PGL(Fin 2, ZMod p) => Matrix.ProjGenLinGroup.map φ g • inf1) '' Gset
  have hbad2fin : bad2.Finite := hSKfin.union (hGfin.image _)
  have hinf2 : ∃ inf2 : ℙ K (Fin 2 → K), inf2 ∉ bad2 := by
    by_contra hall
    push Not at hall
    have : Infinite (ℙ K (Fin 2 → K)) :=
      Infinite.of_injective (affinePt (K := K)) affinePt_injective
    exact Set.infinite_univ (hbad2fin.subset (fun x _ => hall x))
  rcases hinf2 with ⟨inf2, hinf2_not⟩
  have hinf2_not_SK : inf2 ∉ SK := fun h => hinf2_not (Or.inl h)
  obtain ⟨h₁, hh₁⟩ := exists_pgl2_smul_eq_infty inf1
  obtain ⟨h₂, hh₂⟩ := exists_pgl2_smul_eq_infty inf2
  have hfin1 : ∀ x ∈ S, ∃ u : K, h₁ • projMap φ x = affinePt u := by
    intro x hx
    rcases eq_inftyPt_or_exists_affinePt (h₁ • projMap φ x) with heq | hex
    · exfalso
      apply hinf1_not
      have : projMap φ x = inf1 := MulAction.injective h₁ (heq.trans hh₁.symm)
      exact this ▸ ⟨x, hx, rfl⟩
    · exact hex
  have hfin2 : ∀ x ∈ S, ∃ v : K, h₂ • projMap φ x = affinePt v := by
    intro x hx
    rcases eq_inftyPt_or_exists_affinePt (h₂ • projMap φ x) with heq | hex
    · exfalso
      apply hinf2_not_SK
      have : projMap φ x = inf2 := MulAction.injective h₂ (heq.trans hh₂.symm)
      exact this ▸ ⟨x, hx, rfl⟩
    · exact hex
  let Sfin : Finset (ℙ (ZMod p) (Fin 2 → ZMod p)) := hSfin.toFinset
  let uOf : ℙ (ZMod p) (Fin 2 → ZMod p) → K := fun x =>
    if hx : x ∈ S then (hfin1 x hx).choose else 0
  let vOf : ℙ (ZMod p) (Fin 2 → ZMod p) → K := fun x =>
    if hx : x ∈ S then (hfin2 x hx).choose else 0
  have huOf_spec : ∀ x ∈ S, h₁ • projMap φ x = affinePt (uOf x) := fun x hx => by
    simp only [uOf, dite_eq_left hx]
    exact (hfin1 x hx).choose_spec
  have hvOf_spec : ∀ x ∈ S, h₂ • projMap φ x = affinePt (vOf x) := fun x hx => by
    simp only [vOf, dite_eq_left hx]
    exact (hfin2 x hx).choose_spec
  have huOf_inj : Set.InjOn uOf Sfin := by
    intro x hx y hy hxy
    have hx' : x ∈ S := (Set.Finite.mem_toFinset hSfin).mp hx
    have hy' : y ∈ S := (Set.Finite.mem_toFinset hSfin).mp hy
    have h1 := huOf_spec x hx'
    have h2 := huOf_spec y hy'
    rw [hxy, ← h2] at h1
    exact projMap_injective φ (MulAction.injective h₁ h1)
  have hvOf_inj : Set.InjOn vOf Sfin := by
    intro x hx y hy hxy
    have hx' : x ∈ S := (Set.Finite.mem_toFinset hSfin).mp hx
    have hy' : y ∈ S := (Set.Finite.mem_toFinset hSfin).mp hy
    have h1 := hvOf_spec x hx'
    have h2 := hvOf_spec y hy'
    rw [hxy, ← h2] at h1
    exact projMap_injective φ (MulAction.injective h₂ h1)
  let S₁ : Finset K := Sfin.image uOf
  let S₂ : Finset K := Sfin.image vOf
  have hS1_card : S₁.card = S.ncard := by
    rw [Finset.card_image_of_injOn huOf_inj, Set.ncard_eq_toFinset_card S hSfin]
  have hS2_card : S₂.card = S.ncard := by
    rw [Finset.card_image_of_injOn hvOf_inj, Set.ncard_eq_toFinset_card S hSfin]
  have hg_mobius : ∀ g : Gset, ∃ (a b c : K) (hb : b ≠ 0),
      h₂ * Matrix.ProjGenLinGroup.map φ g.val * h₁⁻¹ = affineMobius a b c hb := by
    intro g
    apply exists_affineMobius_of_smul_infty_ne
    intro heq
    apply hinf2_not
    right
    refine ⟨g.val, g.property, ?_⟩
    have h1 : h₂ • (Matrix.ProjGenLinGroup.map φ g.val • inf1) = h₂ • inf2 := by
      calc h₂ • (Matrix.ProjGenLinGroup.map φ g.val • inf1)
          = (h₂ * Matrix.ProjGenLinGroup.map φ g.val * h₁⁻¹) • (h₁ • inf1) := by
              simp [mul_smul]
        _ = (h₂ * Matrix.ProjGenLinGroup.map φ g.val * h₁⁻¹) • inftyPt K := by rw [hh₁]
        _ = inftyPt K := heq
        _ = h₂ • inf2 := hh₂.symm
    exact MulAction.injective h₂ h1
  let f : Gset → K × K × K := fun g =>
    ((hg_mobius g).choose, (hg_mobius g).choose_spec.choose,
      (hg_mobius g).choose_spec.choose_spec.choose)
  have hf_hb : ∀ g : Gset, (f g).2.1 ≠ 0 :=
    fun g => (hg_mobius g).choose_spec.choose_spec.choose_spec.choose
  have hf_eq : ∀ g : Gset, h₂ * Matrix.ProjGenLinGroup.map φ g.val * h₁⁻¹ =
      affineMobius (f g).1 (f g).2.1 (f g).2.2 (hf_hb g) :=
    fun g => (hg_mobius g).choose_spec.choose_spec.choose_spec.choose_spec
  refine ⟨S₁, S₂, hS1_card, hS2_card, f, ?_, ?_⟩
  · intro g₁ g₂ hfg
    apply Subtype.ext
    have h1 := congrArg Prod.fst hfg
    have h2 := congrArg (fun x => x.2.1) hfg
    have h3 := congrArg (fun x => x.2.2) hfg
    have hmob : affineMobius (f g₁).1 (f g₁).2.1 (f g₁).2.2 (hf_hb g₁) =
        affineMobius (f g₂).1 (f g₂).2.1 (f g₂).2.2 (hf_hb g₂) := by
      simp only [affineMobius, h1, h2, h3]
    rw [← hf_eq g₁, ← hf_eq g₂] at hmob
    have hmap : Matrix.ProjGenLinGroup.map φ g₁.val = Matrix.ProjGenLinGroup.map φ g₂.val := by
      have := congrArg (fun x => h₂⁻¹ * x * h₁) hmob
      simpa [mul_assoc] using this
    exact pgl2_map_injective φ hmap
  · intro g
    refine ⟨hf_hb g, ?_⟩
    let Mset : Finset (ℙ (ZMod p) (Fin 2 → ZMod p)) := (Set.toFinite (S ∩ g.val • S)).toFinset
    have hMcard : k ≤ Mset.card := by
      have hg : k ≤ (S ∩ g.val • S).ncard := g.property
      rwa [Set.ncard_eq_toFinset_card (S ∩ g.val • S) (Set.toFinite _)] at hg
    let φM : ℙ (ZMod p) (Fin 2 → ZMod p) → K × K := fun y => (uOf (g.val⁻¹ • y), vOf y)
    have hφM_maps : ∀ y ∈ Mset, φM y ∈ (S₁ ×ˢ S₂).filter (fun uv : K × K =>
        uv.1 ≠ (f g).2.2 ∧ (uv.2 - (f g).1) * (uv.1 - (f g).2.2) = (f g).2.1) := by
      intro y hy
      have hy' : y ∈ S ∩ g.val • S := (Set.Finite.mem_toFinset _).mp hy
      have hyS : y ∈ S := hy'.1
      rcases hy'.2 with ⟨x, hxS, hgx⟩
      have hxg : g.val⁻¹ • y = x := by rw [← hgx, inv_smul_smul]
      rw [Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨Finset.mem_image.mpr ⟨x, (Set.Finite.mem_toFinset hSfin).mpr hxS, by
          dsimp only [φM]; rw [hxg]⟩,
               Finset.mem_image.mpr ⟨y, (Set.Finite.mem_toFinset hSfin).mpr hyS, rfl⟩⟩, ?_⟩
      dsimp only [φM]
      rw [← affineMobius_smul_affinePt_iff (f g).1 (f g).2.1 (f g).2.2 (hf_hb g), ← hf_eq g]
      rw [hxg, ← huOf_spec x hxS, ← hvOf_spec y hyS]
      simp only [mul_smul, inv_smul_smul, ← projMap_pgl2_smul, hgx]
    have hφM_inj : Set.InjOn φM Mset := by
      intro y₁ hy₁ y₂ hy₂ heq
      have hy1S : y₁ ∈ Sfin := (Set.Finite.mem_toFinset hSfin).mpr
        ((Set.Finite.mem_toFinset _).mp hy₁).1
      have hy2S : y₂ ∈ Sfin := (Set.Finite.mem_toFinset hSfin).mpr
        ((Set.Finite.mem_toFinset _).mp hy₂).1
      exact hvOf_inj hy1S hy2S (congrArg Prod.snd heq)
    calc k ≤ Mset.card := hMcard
      _ = (Mset.image φM).card := (Finset.card_image_of_injOn hφM_inj).symm
      _ ≤ ((S₁ ×ˢ S₂).filter (fun uv : K × K =>
            uv.1 ≠ (f g).2.2 ∧ (uv.2 - (f g).1) * (uv.1 - (f g).2.2) = (f g).2.1)).card :=
        Finset.card_le_card (Finset.image_subset_iff.mpr hφM_maps)

end ProjectiveCharts

end Paley.Incidence

end
