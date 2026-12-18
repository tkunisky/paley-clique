/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Tree.WeightedInverseIntegralCert
public import Paley.Higher.LobattoQuadratureBound
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.TietzeExtension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Two projections in a free product

We use the reduced word representation through its compression identities.
All order comparisons are on real quadratic forms. The Gram argument needs only
a right inverse on the relevant range, so it also applies to a corner inverse
extended by zero. Only the finite scalar matrices need a change of basis.
-/

public section

noncomputable section

namespace Paley.Tree

open Matrix MeasureTheory Real Quartet
open scoped RealInnerProductSpace Matrix.Norms.Elementwise

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] {k : ℕ}

/-- Symmetry specified on vectors. -/
@[expose] def SymOp (A : H → H) : Prop := ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫

/-- Nonnegativity in the sense of quadratic forms. -/
@[expose] def PosOp (A : H → H) : Prop := ∀ x, 0 ≤ ⟪x, A x⟫

/-- The two identities used for an orthogonal projection. -/
structure OrthoProj (P : H →L[ℝ] H) : Prop where
  symm : SymOp P
  idem : ∀ x, P (P x) = P x

/-- Complete the square at a single vector. The Gram test need only hold at
the source used in the square. -/
private theorem gram_square {A : H → H} (hs : SymOp A) (hp : PosOp A)
    (x w : H) {c : ℝ} (hw : ⟪w, A w⟫ ≤ c) (hx : ⟪x, A w⟫ = c) :
    c ≤ ⟪x, A x⟫ := by
  have h := hp (x - w)
  rw [inner_sub_left, ← hs, ← hs, inner_sub_right, inner_sub_right, hs x w,
    real_inner_comm x (A w), hs x x, hs w w] at h
  linarith only [h, hw, hx]

/-- Gram-to-Loewner comparison without square roots. The adjoint identity
suffices for the source row, even without a completeness assumption. -/
theorem loewner_of_gram_le {A Ainv : H → H} {M Minv : K → K} {S : K → H} {Sad : H → K}
    (hs : SymOp A) (hp : PosOp A) (ha : ∀ x, A (Ainv x) = x)
    (hm : ∀ y, M (Minv y) = y) (had : ∀ y x, ⟪S y, x⟫ = ⟪y, Sad x⟫)
    (hg : ∀ y, ⟪y, Sad (Ainv (S y))⟫ ≤ ⟪y, M y⟫) (x : H) :
    ⟪Sad x, Minv (Sad x)⟫ ≤ ⟪x, A x⟫ := by
  apply gram_square hs hp x (Ainv (S (Minv (Sad x))))
  · rw [ha, real_inner_comm, had, real_inner_comm (Minv (Sad x))]
    exact (hg (Minv (Sad x))).trans_eq (by rw [hm])
  · rw [ha, real_inner_comm, had, real_inner_comm]

/-- The corner version. Only the product of the precision and its extended
inverse enters the proof. The row is compressed on the output side. -/
theorem loewner_of_compressed_gram_le {P : H →L[ℝ] H} (hP : OrthoProj P)
    {A Ainv : H → H} {M Minv : K → K} {S : K → H} {Sad : H → K}
    (hs : SymOp A) (hp : PosOp A) (ha : ∀ x, A (Ainv x) = P x)
    (hm : ∀ y, M (Minv y) = y) (had : ∀ y x, ⟪S y, x⟫ = ⟪y, Sad x⟫)
    (hg : ∀ y, ⟪y, Sad (P (Ainv (P (S y))))⟫ ≤ ⟪y, M y⟫) (x : H) :
    ⟪Sad (P x), Minv (Sad (P x))⟫ ≤ ⟪P x, A (P x)⟫ := by
  let y := Minv (Sad (P x))
  apply gram_square hs hp (P x) (Ainv (P (S y)))
  · rw [ha, hP.idem, real_inner_comm, hP.symm, had]
    exact (hg y).trans_eq (by rw [show M y = Sad (P x) from hm _, real_inner_comm])
  · rw [ha, hP.idem, real_inner_comm, hP.symm, hP.idem, had, real_inner_comm]

/-! ## Finite matrix amplification -/

/-- The column of $k$ Hilbert vectors with the sum inner product. -/
abbrev Column (k : ℕ) (H : Type*) [NormedAddCommGroup H] := PiLp 2 (fun _ : Fin k => H)

variable {M : Matrix (Fin k) (Fin k) ℝ}

/-- Amplification of a scalar matrix. -/
@[expose] def matrixLift (N : Matrix (Fin k) (Fin k) ℝ) (x : Column k H) : Column k H :=
  WithLp.toLp 2 fun i => ∑ j, N i j • x j

/-- Diagonal action of a first-letter projection or another operator. -/
@[expose] def diagAct (P : H →L[ℝ] H) (x : Column k H) : Column k H :=
  WithLp.toLp 2 fun i => P (x i)

theorem matrixLift_mul (N L : Matrix (Fin k) (Fin k) ℝ) (x : Column k H) :
    matrixLift (N * L) x = matrixLift N (matrixLift L x) := by
  ext i
  simp only [matrixLift, WithLp.ofLp_toLp, Matrix.mul_apply, Finset.sum_smul,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]

@[simp] theorem matrixLift_one (x : Column k H) : matrixLift 1 x = x := by
  ext i
  simp [matrixLift, Matrix.one_apply]

theorem matrixLift_inv (h : IsUnit M) (x : Column k H) :
    matrixLift M (matrixLift M⁻¹ x) = x := by
  rw [← matrixLift_mul, Matrix.mul_nonsing_inv _ (M.isUnit_iff_isUnit_det.mp h), matrixLift_one]

theorem matrixLift_inv_left (h : IsUnit M) (x : Column k H) :
    matrixLift M⁻¹ (matrixLift M x) = x := by
  rw [← matrixLift_mul, Matrix.nonsing_inv_mul _ (M.isUnit_iff_isUnit_det.mp h), matrixLift_one]

theorem matrixLift_comm (P : H →L[ℝ] H) (x : Column k H) :
    diagAct P (matrixLift M x) = matrixLift M (diagAct P x) := by
  ext i
  simp [diagAct, matrixLift, map_sum]

theorem matrixLift_adjoint (N : Matrix (Fin k) (Fin k) ℝ) (x y : Column k H) :
    ⟪matrixLift N x, y⟫ = ⟪x, matrixLift Nᴴ y⟫ := by
  simp only [PiLp.inner_apply, matrixLift, sum_inner, inner_sum,
    real_inner_smul_left, real_inner_smul_right, conjTranspose_apply, star_trivial]
  rw [Finset.sum_comm]

theorem matrixLift_symm (h : M.IsHermitian) : SymOp (matrixLift M (H := H)) := by
  intro x y
  rw [matrixLift_adjoint, h.eq]

theorem diagAct_symm {P : H →L[ℝ] H} (h : SymOp P) : SymOp (diagAct (k := k) P) := by
  intro x y
  simp only [PiLp.inner_apply, diagAct, h _ _]

theorem diagAct_idem {P : H →L[ℝ] H} (h : OrthoProj P) (x : Column k H) :
    diagAct P (diagAct P x) = diagAct P x := by
  ext i
  exact h.idem _

private theorem eigenbasis (h : M.IsHermitian) :
    let U : Matrix (Fin k) (Fin k) ℝ := h.eigenvectorUnitary
    IsUnit U ∧ Uᴴ * M * U = diagonal h.eigenvalues := by
  refine ⟨Unitary.isUnit_coe, ?_⟩
  simpa only [Unitary.conjStarAlgAut_star_apply, star_eq_conjTranspose,
    RCLike.ofReal_real_eq_id, Function.id_comp] using h.conjStarAlgAut_star_eigenvectorUnitary

private theorem lift_congr (U N : Matrix (Fin k) (Fin k) ℝ) (x y : Column k H) :
    ⟪matrixLift U x, matrixLift N (matrixLift U y)⟫ =
      ⟪x, matrixLift (Uᴴ * N * U) y⟫ := by
  rw [matrixLift_adjoint, matrixLift_mul, matrixLift_mul]

private theorem lift_diag (t : Fin k → ℝ) (x y : Column k H) :
    ⟪x, matrixLift (diagonal t) y⟫ = ∑ i, t i * ⟪x i, y i⟫ := by
  simp [PiLp.inner_apply, matrixLift, diagonal_apply, real_inner_smul_right]

/-- A nonnegative scalar matrix preserves a comparison of quadratic forms
after amplification. No commutation of the two projections is needed. -/
theorem matrixLift_mono (h : M.PosSemidef) {P Q : H →L[ℝ] H}
    (hle : ∀ x, ⟪x, P x⟫ ≤ ⟪x, Q x⟫) (x : Column k H) :
    ⟪x, matrixLift M (diagAct P x)⟫ ≤ ⟪x, matrixLift M (diagAct Q x)⟫ := by
  obtain ⟨hu, he⟩ := eigenbasis h.isHermitian
  let U : Matrix (Fin k) (Fin k) ℝ := h.isHermitian.eigenvectorUnitary
  obtain ⟨y, rfl⟩ : ∃ y, x = matrixLift U y := ⟨_, (matrixLift_inv hu x).symm⟩
  rw [matrixLift_comm, matrixLift_comm, lift_congr, lift_congr, he, lift_diag, lift_diag]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hle _) (h.eigenvalues_nonneg i)

theorem matrixLift_le {N : Matrix (Fin k) (Fin k) ℝ} (h : (M - N).PosSemidef)
    (x : Column k H) : ⟪x, matrixLift N x⟫ ≤ ⟪x, matrixLift M x⟫ := by
  have hpos := matrixLift_mono h (P := 0) (Q := 1)
    (fun v => by simp) x
  have h₀ : diagAct 0 x = 0 := by ext; simp [diagAct]
  have h₁ : diagAct 1 x = x := by ext; simp [diagAct]
  have hsub : matrixLift (M - N) x = matrixLift M x - matrixLift N x := by
    ext
    simp [matrixLift, sub_smul, Finset.sum_sub_distrib]
  have hz : matrixLift (M - N) (0 : Column k H) = 0 := by ext; simp [matrixLift]
  rwa [h₀, h₁, hz, inner_zero_right, hsub, inner_sub_right, sub_nonneg] at hpos

theorem matrixLift_pos (h : M.PosSemidef) : PosOp (matrixLift M (H := H)) := by
  intro x
  have he : matrixLift 0 x = 0 := by ext; simp [matrixLift]
  have hle := matrixLift_le (N := 0) (M := M) (by rwa [sub_zero]) x
  rwa [he, inner_zero_right] at hle

/-! ## The two first-letter projections -/

variable {P₁ P₂ : H →L[ℝ] H} {A Ainv : H → H} {F : Column k H → H} {Fad : H → Column k H}
  {G L Linv : Column k H → Column k H}

theorem cover_of_vacuum {V : H →L[ℝ] H} (hv : PosOp V) (he : P₁ + P₂ = 1 + V) (x : H) :
    ⟪x, (1 - P₂) x⟫ ≤ ⟪x, P₁ x⟫ := by
  have h := congrArg (fun T : H →L[ℝ] H => ⟪x, T x⟫) he
  simp only [add_apply, one_apply_eq_self, inner_add_right] at h
  rw [sub_apply, one_apply_eq_self, inner_sub_right]
  linarith only [h, hv x]

/-- Cost of the first projection, paid by the inner precision. -/
theorem first_projection_bound {A Ainv : K → K} {F : Column k H → K}
    {Fad : K → Column k H} (h₁ : OrthoProj P₁) (hM : M.PosDef)
    (hs : SymOp A) (hp : PosOp A) (ha : ∀ x, A (Ainv x) = x)
    (hf : ∀ v x, ⟪F v, x⟫ = ⟪v, Fad x⟫)
    (hinner : ∀ v, let w := diagAct P₁ v
      ⟪F w, Ainv (F w)⟫ ≤ ⟪w, matrixLift M w⟫) (x : K) :
    ⟪Fad x, matrixLift M⁻¹ (diagAct P₁ (Fad x))⟫ ≤ ⟪x, A x⟫ := by
  have had (v : Column k H) (y : K) :
      ⟪F (diagAct P₁ v), y⟫ = ⟪v, diagAct P₁ (Fad y)⟫ := by
    rw [hf, diagAct_symm h₁.symm _ _]
  have hg (v : Column k H) :
      ⟪v, diagAct P₁ (Fad (Ainv (F (diagAct P₁ v))))⟫ ≤ ⟪v, matrixLift M v⟫ := by
    rw [← had]
    refine (hinner v).trans ?_
    rw [diagAct_symm h₁.symm _ _, matrixLift_comm, diagAct_idem h₁]
    have h := matrixLift_mono hM.posSemidef (P := P₁) (Q := 1) (fun y => by
      have hn := real_inner_self_nonneg (x := y - P₁ y)
      rw [inner_sub_left, inner_sub_right, inner_sub_right, h₁.symm y (P₁ y), h₁.idem,
        real_inner_comm y (P₁ y)] at hn
      rw [one_apply_eq_self]
      linarith only [hn]) v
    rwa [show diagAct 1 v = v by ext; simp [diagAct]] at h
  have h := loewner_of_gram_le hs hp ha (matrixLift_inv hM.isUnit) had hg x
  rwa [diagAct_symm h₁.symm _ _, matrixLift_comm, diagAct_idem h₁] at h

/-- The inverse test on words not starting in the second factor. -/
theorem second_projection_bound (h₂ : OrthoProj P₂) (hM : M.PosDef)
    (hs : SymOp L) (hp : PosOp L) (ha : ∀ v, L (Linv v) = v)
    (houter : ∀ v, let w := diagAct P₂ v
      ⟪w, Linv w⟫ ≤ ⟪w, matrixLift M w⟫) (v : Column k H) :
    ⟪v, matrixLift M⁻¹ (diagAct P₂ v)⟫ ≤ ⟪v, L v⟫ :=
  first_projection_bound h₂ hM hs hp ha (F := id) (Fad := id) (fun _ _ => rfl) houter v

/-- Form version, allowing a singular second pencil at a spectral edge. -/
theorem two_projections_of_form (h₁ : OrthoProj P₁) (hM : M.PosDef)
    (hcover : ∀ x, ⟪x, (1 - P₂) x⟫ ≤ ⟪x, P₁ x⟫)
    (hs : SymOp A) (hp : PosOp A) (ha : ∀ x, A (Ainv x) = x)
    (hf : ∀ v x, ⟪F v, x⟫ = ⟪v, Fad x⟫)
    (hinner : ∀ v, let w := diagAct P₁ v
      ⟪F w, Ainv (F w)⟫ ≤ ⟪w, matrixLift M w⟫)
    (hform : ∀ v, ⟪v, matrixLift M⁻¹ (diagAct P₂ v)⟫ ≤
      ⟪v, matrixLift M⁻¹ v⟫ - ⟪v, G v⟫) (x : H) :
    ⟪Fad x, G (Fad x)⟫ ≤ ⟪x, A x⟫ := by
  refine le_trans ?_ (first_projection_bound h₁ hM hs hp ha hf hinner x)
  refine le_trans ?_ (matrixLift_mono hM.inv.posSemidef hcover (Fad x))
  have he (v : Column k H) : matrixLift M⁻¹ (diagAct (1 - P₂) v) =
      matrixLift M⁻¹ v - matrixLift M⁻¹ (diagAct P₂ v) := by
    ext
    simp [matrixLift, diagAct, smul_sub, Finset.sum_sub_distrib]
  rw [he, inner_sub_right]
  linarith only [hform (Fad x)]

/-- Lemma 11.3 (`lem:projection`). The two trace tests are written after compression to the vacuum
and words not starting in the corresponding factor. -/
theorem two_projections_free_product (h₁ : OrthoProj P₁) (h₂ : OrthoProj P₂)
    (hcover : ∀ x, ⟪x, (1 - P₂) x⟫ ≤ ⟪x, P₁ x⟫) (hM : M.PosDef)
    (hs : SymOp A) (hp : PosOp A) (ha : ∀ x, A (Ainv x) = x)
    (hf : ∀ v x, ⟪F v, x⟫ = ⟪v, Fad x⟫)
    (hinner : ∀ v, let w := diagAct P₁ v
      ⟪F w, Ainv (F w)⟫ ≤ ⟪w, matrixLift M w⟫)
    (hl : ∀ v, L v = matrixLift M⁻¹ v - G v)
    (hls : SymOp L) (hlp : PosOp L) (hli : ∀ v, L (Linv v) = v)
    (houter : ∀ v, let w := diagAct P₂ v
      ⟪w, Linv w⟫ ≤ ⟪w, matrixLift M w⟫) (x : H) :
    ⟪Fad x, G (Fad x)⟫ ≤ ⟪x, A x⟫ := by
  apply two_projections_of_form h₁ hM hcover hs hp ha hf hinner _ x
  intro v
  simpa only [hl, inner_sub_right] using second_projection_bound h₂ hM hls hlp hli houter v

/-- Trace form of Lemma 11.3 (`lem:projection`). Here N₁ and N₂ are the two scalar matrices
obtained by taking traces entrywise. The equalities are the compression
identities of the two factors. -/
theorem two_projections_of_traces {N₁ N₂ : Matrix (Fin k) (Fin k) ℝ}
    (h₁ : OrthoProj P₁) (h₂ : OrthoProj P₂)
    (hcover : ∀ x, ⟪x, (1 - P₂) x⟫ ≤ ⟪x, P₁ x⟫) (hM : M.PosDef)
    (hs : SymOp A) (hp : PosOp A) (ha : ∀ x, A (Ainv x) = x)
    (hf : ∀ v x, ⟪F v, x⟫ = ⟪v, Fad x⟫)
    (hl : ∀ v, L v = matrixLift M⁻¹ v - G v)
    (hls : SymOp L) (hlp : PosOp L) (hli : ∀ v, L (Linv v) = v)
    (hc₁ : ∀ v, let w := diagAct P₁ v
      ⟪F w, Ainv (F w)⟫ = ⟪w, matrixLift N₁ w⟫)
    (hc₂ : ∀ v, let w := diagAct P₂ v
      ⟪w, Linv w⟫ = ⟪w, matrixLift N₂ w⟫)
    (ht₁ : (M - N₁).PosSemidef) (ht₂ : (M - N₂).PosSemidef) (x : H) :
    ⟪Fad x, G (Fad x)⟫ ≤ ⟪x, A x⟫ :=
  two_projections_free_product h₁ h₂ hcover hM hs hp ha hf
    (fun v => (hc₁ v).trans_le (matrixLift_le ht₁ _)) hl hls hlp hli
    (fun v => (hc₂ v).trans_le (matrixLift_le ht₂ _)) x

/-! ## Two projections over the Mellin base -/

section Mellin

variable {P E QD QH T Ti D d C B Bi : H →L[ℝ] H} {V R Ri : K →L[ℝ] K}
  {U : K →L[ℝ] H} {Uad : H →L[ℝ] K}

private theorem projected_cost {Q N : H →L[ℝ] H} (hq : OrthoProj Q)
    (hp : PosOp N) (hc : ∀ x, Q (N x) = N (Q x)) (x : H) :
    ⟪Q x, N (Q x)⟫ ≤ ⟪x, N x⟫ := by
  have h := hp (x - Q x)
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hq.symm x (N x),
    hq.symm x (N (Q x)), hc, hc, hq.idem] at h
  rw [hq.symm, hc, hq.idem]
  linarith only [h]

/-- The signed test gives $B_s(h) \succeq T Q_H$. -/
theorem signed_projection_bound (hq : OrthoProj QH) (hs : SymOp B) (hp : PosOp B)
    (hb : ∀ x, B (Bi x) = x) (hti : PosOp Ti) (ht : ∀ x, Ti (T x) = x)
    (hc : ∀ x, QH (Ti x) = Ti (QH x)) (hc' : ∀ x, QH (T x) = T (QH x))
    (hg : ∀ x, ⟪QH x, Bi (QH x)⟫ ≤ ⟪QH x, Ti (QH x)⟫) (x : H) :
    ⟪x, T (QH x)⟫ ≤ ⟪x, B x⟫ := by
  have h := loewner_of_gram_le hs hp hb ht hq.symm (fun y => by
    rw [← hq.symm]
    exact (hg y).trans (projected_cost hq hti hc y)) x
  rwa [hq.symm, hc', hq.idem] at h

/-- Equation (appC1), with C denoting the signed term $hC$. -/
theorem appC1 (he : B = T + d - C)
    (hb : ∀ y, ⟪y, T (QH y)⟫ ≤ ⟪y, B y⟫) (P : H →L[ℝ] H) (x : H) :
    -⟪P x, T (P x - QH (P x))⟫ ≤ ⟪P x, d (P x) - C (P x)⟫ := by
  have h := hb (P x)
  rw [he, sub_apply, add_apply, inner_sub_right, inner_add_right] at h
  rw [map_sub, inner_sub_right, inner_sub_right]
  linarith only [h]

/-- The empty deterministic prefix on the corner. -/
theorem deterministic_projection_bound (hP : OrthoProj P) (hq : OrthoProj QD)
    (hs : SymOp A) (hp : PosOp A) (ha : ∀ x, A (Ainv x) = P x)
    (hti : PosOp Ti) (ht : ∀ x, Ti (T x) = x)
    (hc : ∀ x, QD (Ti x) = Ti (QD x)) (hc' : ∀ x, QD (T x) = T (QD x))
    (hg : ∀ x, ⟪QD x, P (Ainv (P (QD x)))⟫ ≤ ⟪QD x, Ti (QD x)⟫) (x : H) :
    ⟪P x, T (QD (P x))⟫ ≤ ⟪P x, A (P x)⟫ := by
  have h := loewner_of_compressed_gram_le hP hs hp ha ht hq.symm (fun y => by
    rw [← hq.symm]
    exact (hg y).trans (projected_cost hq hti hc y)) x
  rwa [hq.symm, hc', hq.idem] at h

/-- The source row on the deterministic sector. The vacuum projection V
acts on the source space, allowing any number of columns. -/
theorem vacuum_projection_bound (hP : OrthoProj P) (hv : OrthoProj V)
    (hs : SymOp A) (hp : PosOp A) (ha : ∀ x, A (Ainv x) = P x)
    (hri : PosOp Ri) (hr : ∀ x, Ri (R x) = x)
    (hc : ∀ x, V (Ri x) = Ri (V x)) (hc' : ∀ x, V (R x) = R (V x))
    (hu : ∀ y x, ⟪U y, x⟫ = ⟪y, Uad x⟫)
    (hg : ∀ y, ⟪U (V y), P (Ainv (P (U (V y))))⟫ ≤ ⟪V y, Ri (V y)⟫) (x : H) :
    ⟪P x, U (R (V (Uad (P x))))⟫ ≤ ⟪P x, A (P x)⟫ := by
  have had (y : K) (z : H) : ⟪U (V y), z⟫ = ⟪y, V (Uad z)⟫ := by rw [hu, hv.symm]
  have h := loewner_of_compressed_gram_le hP hs hp ha hr had (fun y => by
    rw [← had]
    exact (hg y).trans (projected_cost hv hri hc y)) x
  rw [real_inner_comm, hu, real_inner_comm]
  rwa [hv.symm, hc', hv.idem] at h

/-- Structural identities of the deterministic sector. No commutation
between the corner P and the base multiplier T is imposed. -/
structure MellinSplit (E P QD QH : H →L[ℝ] H) (A : H → H)
    (U : K →L[ℝ] H) (V : K →L[ℝ] K) : Prop where
  det : OrthoProj E
  corner : ∀ x, E (P x) = P (E x)
  reduces : ∀ x, E (A x) = A (E x)
  empty : ∀ x, QH (E x) = E x
  signed : ∀ x, (x - E x) - QH (x - E x) = QD (x - E x)
  vac : ∀ y, E (U (V y)) = U (V y)

/-- Add the costs on orthogonal sectors. The signed operator itself
need not preserve the deterministic sector. -/
theorem mellin_split_bound (h : MellinSplit E P QD QH A U V)
    (hP : OrthoProj P) (ha : ∀ y, A (P y) = D (P y) - P (d (P y)))
    (hu : ∀ y x, ⟪U y, x⟫ = ⟪y, Uad x⟫) (hv : OrthoProj V)
    (hcv : ∀ y, V (R y) = R (V y)) (ht : ∀ x, E (T x) = T (E x))
    (hd : ∀ x, E (QD x) = QD (E x)) (hs : SymOp A)
    (hb : ∀ x, -⟪P x, T (P x - QH (P x))⟫ ≤ ⟪P x, d (P x) - C (P x)⟫)
    (hq : ∀ x, ⟪P x, T (QD (P x))⟫ ≤ ⟪P x, A (P x)⟫)
    (hf : ∀ x, ⟪P x, U (R (V (Uad (P x))))⟫ ≤ ⟪P x, A (P x)⟫) (x : H) :
    ⟪P x, U (R (V (Uad (P x))))⟫ ≤ ⟪P x, D (P x) - P (C (P x))⟫ := by
  let y := E (P x)
  let w := P x - y
  have hy : P (E x) = y := (h.corner x).symm
  have hw : P (x - E x) = w := by rw [map_sub, hy]
  have ew : E w = 0 := by simp only [w, y, map_sub, h.det.idem, sub_self]
  have split : ⟪w, A w⟫ = ⟪P x, A (P x)⟫ - ⟪y, A y⟫ := by
    have h₁ : ⟪y, A w⟫ = 0 := by
      unfold y
      rw [h.det.symm, h.reduces, ew, real_inner_comm, hs, inner_zero_left]
    have h₂ : ⟪A y, P x⟫ = ⟪y, A y⟫ := by
      unfold y
      rw [← h.reduces, h.det.symm, real_inner_comm, ← h.det.symm (E (P x)), h.det.idem]
    change ⟪P x - y, A w⟫ = _
    rw [inner_sub_left, h₁, sub_zero, ← hs, show w = P x - y from rfl,
      inner_sub_right, hs, real_inner_comm y, ← hs y, h₂]
  have cost : ⟪P x, T (P x - QH (P x))⟫ = ⟪w, T (QD w)⟫ := by
    have he : P x - QH (P x) = QD w := by
      have he := h.signed (P x)
      rw [map_sub, h.empty] at he
      rw [← show P x - y - (QH (P x) - y) = QD w from he]
      abel
    have he' : ⟪y, T (QD w)⟫ = 0 := by
      unfold y
      rw [h.det.symm, ht, hd, ew, map_zero, map_zero, inner_zero_right]
    rw [he]
    change _ = ⟪P x - y, T (QD w)⟫
    rw [inner_sub_left, he', sub_zero]
  have vac : V (Uad (P x)) = V (Uad y) := by
    apply ext_inner_left ℝ
    intro z
    rw [← hv.symm, ← hv.symm, ← hu, ← hu, ← h.vac z, h.det.symm, h.vac]
  have hf' := hf (E x)
  rw [hy, ← vac] at hf'
  have hsource (z : K) : ⟪y, U (R (V z))⟫ = ⟪P x, U (R (V z))⟫ := by
    unfold y
    rw [h.det.symm, ← hcv, h.vac]
  rw [hsource] at hf'
  have hq' := hq (x - E x)
  rw [hw, split, ← cost] at hq'
  have he := hb x
  rw [inner_sub_right] at he
  rw [ha, inner_sub_right, ← hP.symm, hP.idem] at hq'
  rw [inner_sub_right, ← hP.symm, hP.idem]
  linarith only [he, hq', hf']

/-- Lemma 15.2 (`lem:base`) and Appendix C.1. The three hypotheses at the end are the
vacuum, deterministic and signed inverse tests in the word representation. -/
theorem projection_over_mellin_base (h : MellinSplit E P QD QH A U V)
    (hP : OrthoProj P) (hv : OrthoProj V) (hd : OrthoProj QD) (hh : OrthoProj QH)
    (ha : ∀ y, A (P y) = D (P y) - P (d (P y))) (hb : B = T + d - C)
    (has : SymOp A) (hap : PosOp A) (hai : ∀ x, A (Ainv x) = P x)
    (hbs : SymOp B) (hbp : PosOp B) (hbi : ∀ x, B (Bi x) = x)
    (hti : PosOp Ti) (ht : ∀ x, Ti (T x) = x)
    (hri : PosOp Ri) (hr : ∀ x, Ri (R x) = x)
    (hu : ∀ y x, ⟪U y, x⟫ = ⟪y, Uad x⟫)
    (hcv : ∀ y, V (R y) = R (V y)) (hcvi : ∀ y, V (Ri y) = Ri (V y))
    (het : ∀ x, E (T x) = T (E x)) (hed : ∀ x, E (QD x) = QD (E x))
    (hdt : ∀ x, QD (T x) = T (QD x)) (hdti : ∀ x, QD (Ti x) = Ti (QD x))
    (hht : ∀ x, QH (T x) = T (QH x)) (hhti : ∀ x, QH (Ti x) = Ti (QH x))
    (h₁ : ∀ y, ⟪U (V y), P (Ainv (P (U (V y))))⟫ ≤ ⟪V y, Ri (V y)⟫)
    (h₂ : ∀ x, ⟪QD x, P (Ainv (P (QD x)))⟫ ≤ ⟪QD x, Ti (QD x)⟫)
    (h₃ : ∀ x, ⟪QH x, Bi (QH x)⟫ ≤ ⟪QH x, Ti (QH x)⟫) (x : H) :
    ⟪P x, U (R (V (Uad (P x))))⟫ ≤ ⟪P x, D (P x) - P (C (P x))⟫ :=
  mellin_split_bound h hP ha hu hv hcv het hed has
    (appC1 hb (signed_projection_bound hh hbs hbp hbi hti ht hhti hht h₃) P)
    (deterministic_projection_bound hP hd has hap hai hti ht hdti hdt h₂)
    (vacuum_projection_bound hP hv has hap hai hri hr hcvi hcv hu h₁) x

open Paley.Higher

/-- The signed inverse trace over a fixed Mellin fiber. -/
@[expose] def row13SignedTrace (s : ℝ) :=
  ∫ x in (-2 : ℝ)..2, ∫ y in (-2 : ℝ)..2, (semicircleDensity x * semicircleDensity y) •
    (row13DEval s + row13T s - ((x + y) / 2) • row13Coupling)⁻¹

/-- Supply the third inverse test of the Mellin lemma from the continuous
Row 13 certificate. The two equalities express the direct integral on the
range of the signed word projection, in the same fiber coordinates. -/
theorem row13_signed_compression {μ : Measure ℝ}
    (hs : ∀ᵐ s ∂μ, s ∈ Set.Icc (-1 : ℝ) 1) (v : H → ℝ → Column 2 K)
    (hb : ∀ x, ⟪QH x, Bi (QH x)⟫ =
      ∫ s, ⟪v x s, matrixLift (row13SignedTrace s) (v x s)⟫ ∂μ)
    (ht : ∀ x, ⟪QH x, Ti (QH x)⟫ =
      ∫ s, ⟪v x s, matrixLift (row13T s)⁻¹ (v x s)⟫ ∂μ)
    (hi : ∀ x, Integrable (fun s => ⟪v x s, matrixLift (row13SignedTrace s) (v x s)⟫) μ)
    (hj : ∀ x, Integrable (fun s => ⟪v x s, matrixLift (row13T s)⁻¹ (v x s)⟫) μ) (x : H) :
    ⟪QH x, Bi (QH x)⟫ ≤ ⟪QH x, Ti (QH x)⟫ := by
  rw [hb, ht]
  exact integral_mono_ae (hi x) (hj x)
    (hs.mono fun s h => matrixLift_le (row13_continuous_signed_bound s h).2.posSemidef _)

/-- The corner bound for Row 13. The full signed pencil acts by multiplication
in the joint spectral variables. On the signed word projection the inverse
acts after compression by its conditional trace. The continuous certificate
supplies both positivity of the pencil and the signed inverse inequality. -/
theorem row13_projection_over_mellin_base {μ : Measure ℝ} {ν : Measure (ℝ × ℝ)}
    (h : MellinSplit E P QD QH A U V)
    (hP : OrthoProj P) (hv : OrthoProj V) (hd : OrthoProj QD) (hh : OrthoProj QH)
    (ha : ∀ y, A (P y) = D (P y) - P (d (P y))) (hb : B = T + d - C)
    (has : SymOp A) (hap : PosOp A) (hai : ∀ x, A (Ainv x) = P x)
    (hbs : SymOp B) (hbi : ∀ x, B (Bi x) = x)
    (hti : PosOp Ti) (ht : ∀ x, Ti (T x) = x)
    (hri : PosOp Ri) (hr : ∀ x, Ri (R x) = x)
    (hu : ∀ y x, ⟪U y, x⟫ = ⟪y, Uad x⟫)
    (hcv : ∀ y, V (R y) = R (V y)) (hcvi : ∀ y, V (Ri y) = Ri (V y))
    (het : ∀ x, E (T x) = T (E x)) (hed : ∀ x, E (QD x) = QD (E x))
    (hdt : ∀ x, QD (T x) = T (QD x)) (hdti : ∀ x, QD (Ti x) = Ti (QD x))
    (hht : ∀ x, QH (T x) = T (QH x)) (hhti : ∀ x, QH (Ti x) = Ti (QH x))
    (h₁ : ∀ y, ⟪U (V y), P (Ainv (P (U (V y))))⟫ ≤ ⟪V y, Ri (V y)⟫)
    (h₂ : ∀ x, ⟪QD x, P (Ainv (P (QD x)))⟫ ≤ ⟪QD x, Ti (QD x)⟫)
    (hs : ∀ᵐ s ∂μ, s ∈ Set.Icc (-1 : ℝ) 1)
    (hy : ∀ᵐ p ∂ν, p.1 ∈ Set.Icc (-1 : ℝ) 1 ∧ p.2 ∈ Set.Icc (-2 : ℝ) 2)
    (w : H → ℝ × ℝ → Column 2 H) (v : H → ℝ → Column 2 H)
    (hw : ∀ x, ⟪x, B x⟫ = ∫ p, ⟪w x p, matrixLift
      (row13DEval p.1 + row13T p.1 - p.2 • row13Coupling) (w x p)⟫ ∂ν)
    (hB : ∀ x, ⟪QH x, Bi (QH x)⟫ =
      ∫ s, ⟪v x s, matrixLift (row13SignedTrace s) (v x s)⟫ ∂μ)
    (hT : ∀ x, ⟪QH x, Ti (QH x)⟫ =
      ∫ s, ⟪v x s, matrixLift (row13T s)⁻¹ (v x s)⟫ ∂μ)
    (hi : ∀ x, Integrable (fun s => ⟪v x s, matrixLift (row13SignedTrace s) (v x s)⟫) μ)
    (hj : ∀ x, Integrable (fun s => ⟪v x s, matrixLift (row13T s)⁻¹ (v x s)⟫) μ) (x : H) :
    ⟪P x, U (R (V (Uad (P x))))⟫ ≤ ⟪P x, D (P x) - P (C (P x))⟫ := by
  have hbp : PosOp B := by
    intro y
    rw [hw]
    exact integral_nonneg_of_ae (hy.mono fun p hp =>
      matrixLift_pos ((row13_continuous_signed_bound p.1 hp.1).1 p.2 hp.2).posSemidef _)
  exact projection_over_mellin_base h hP hv hd hh ha hb has hap hai hbs hbp hbi hti ht
    hri hr hu hcv hcvi het hed hdt hdti hht hhti h₁ h₂ (row13_signed_compression hs v hB hT hi hj) x

end Mellin

/-! ## Scalar Cauchy tests -/

private theorem bounded_denom {z : ℝ} (hz : z ^ 2 ≤ 2) (t : ℝ) :
    0 < 1 + t ^ 2 - t * z := by
  nlinarith only [hz, sq_nonneg (2 * t - z)]

/-- Pairing opposite points gives an affine majorant in the square.
The unused slack in the denominator is $t^4 + t^2(2-z^2)$. -/
theorem paired_cauchy_le {z : ℝ} (hz : z ^ 2 ≤ 2) (t : ℝ) :
    (1 + t ^ 2 - t * z)⁻¹ + (1 + t ^ 2 - t * -z)⁻¹ ≤
      2 / (1 + t ^ 2) * (1 + t ^ 2 * z ^ 2) := by
  have hp := bounded_denom hz t
  have hn := bounded_denom (z := -z) (by rwa [neg_sq]) t
  have h : 0 ≤ t ^ 2 * z ^ 2 * (t ^ 4 + t ^ 2 * (2 - z ^ 2)) :=
    mul_nonneg (by positivity) (add_nonneg (by positivity)
      (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hz)))
  rw [mul_neg] at hn ⊢
  field_simp
  linarith only [h]

/-- Corollary 11.4 (`cor:matrix`), scalar test for symmetric laws of radius at most
$\sqrt{2}$ and second moment at most one. -/
theorem cor_matrix_scalar_cauchy {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hs : μ.map (fun z => -z) = μ) (hr : ∀ᵐ z ∂μ, z ^ 2 ≤ 2)
    (hv : (∫ z, z ^ 2 ∂μ) ≤ 1) (t : ℝ) :
    (∫ z, (1 + t ^ 2 - t * z)⁻¹ ∂μ) ≤ 1 := by
  let f := fun z : ℝ => (1 + t ^ 2 - t * z)⁻¹
  have hc : IsCompact {z : ℝ | z ^ 2 ≤ 2} := by
    rw [show {z : ℝ | z ^ 2 ≤ 2} = Set.Icc (-√2) √2 by
      ext z
      exact (Real.sq_le (by norm_num : (0 : ℝ) ≤ 2))]
    exact isCompact_Icc
  have hi {g : ℝ → ℝ} (h : ContinuousOn g {z : ℝ | z ^ 2 ≤ 2}) : Integrable g μ := by
    have h' := h.integrableOn_compact (μ := μ) hc
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem
      (show ∀ᵐ z ∂μ, z ∈ {z : ℝ | z ^ 2 ≤ 2} from hr)] at h'
  have hf : Integrable f μ :=
    hi (ContinuousOn.inv₀ (by fun_prop) fun _ hz => (bounded_denom hz t).ne')
  have hn : Integrable (fun z => f (-z)) μ :=
    hi (ContinuousOn.inv₀ (by fun_prop) fun z hz =>
      (bounded_denom (z := -z) (by rw [neg_sq]; exact hz) t).ne')
  have he : (∫ z, f (-z) ∂μ) = ∫ z, f z ∂μ := by
    rw [← integral_map (φ := fun z : ℝ => -z) (by fun_prop)
      (show AEStronglyMeasurable f (μ.map (fun z => -z)) by
        rw [hs]; exact hf.aestronglyMeasurable), hs]
  have hi₂ : Integrable (fun z : ℝ => z ^ 2) μ := hi (by fun_prop)
  have h := integral_mono_ae (hf.add hn)
    (((integrable_const (μ := μ) (1 : ℝ)).add (hi₂.const_mul (t ^ 2))).const_mul
      (2 / (1 + t ^ 2))) (hr.mono fun _ hz => paired_cauchy_le hz t)
  simp only [Pi.add_apply, integral_add hf hn, he, integral_const_mul,
    integral_add (integrable_const _) (hi₂.const_mul _), integral_const,
    probReal_univ, one_smul] at h
  have h' : 2 / (1 + t ^ 2) * (1 + t ^ 2 * ∫ z, z ^ 2 ∂μ) ≤ 2 := by
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left hv (sq_nonneg t)]
  change (∫ z, f z ∂μ) ≤ 1
  linarith only [h, h']

private theorem trig_denom {t : ℝ} (ht : |t| < 1) (x : ℝ) :
    0 < 1 - t * cos x ∧ 0 < 1 + t ^ 2 - t * (2 * cos x) := by
  have h := (le_abs_self (t * cos x)).trans (by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg t) (abs_cos_le_one x) :
      |t * cos x| ≤ |t|)
  exact ⟨by linarith, by nlinarith [sq_pos_of_pos (sub_pos.mpr ht), sq_abs t]⟩

private def trigPrimitive (t x : ℝ) :=
  (x + sin x / t - (1 - t ^ 2) / t ^ 2 * arctan (t * sin x / (1 - t * cos x))) / π

private theorem trig_deriv {t : ℝ} (ht : |t| < 1) (ht₀ : t ≠ 0) (x : ℝ) :
    HasDerivAt (trigPrimitive t)
      (2 * sin x ^ 2 / ((1 + t ^ 2 - t * (2 * cos x)) * π)) x := by
  obtain ⟨hd, hp⟩ := trig_denom ht x
  have ha := (((hasDerivAt_sin x).const_mul t).div
    (((hasDerivAt_cos x).const_mul t).const_sub 1) hd.ne').arctan
  have he : 1 + (t * sin x / (1 - t * cos x)) ^ 2 =
      (1 + t ^ 2 - t * (2 * cos x)) / (1 - t * cos x) ^ 2 := by
    field_simp
    rw [sin_sq]
    ring
  simp only [Pi.div_apply] at ha
  rw [he] at ha
  have h := (((hasDerivAt_id' x).add ((hasDerivAt_sin x).div_const t)).sub
    (ha.const_mul ((1 - t ^ 2) / t ^ 2))).div_const π
  convert h using 1
  · rfl
  generalize hD : 1 + t ^ 2 - t * (2 * cos x) = D at hp ⊢
  generalize heq : 1 - t * cos x = e at hd ⊢
  field_simp
  rw [← hD, ← heq]
  simp only [sin_sq]
  ring

private def trigDensity (t x : ℝ) :=
  2 * sin x ^ 2 / ((1 + t ^ 2 - t * (2 * cos x)) * π)

private theorem semicircle_trig (t : ℝ) :
    (∫ z in (-2 : ℝ)..2, semicircleDensity z / (1 + t ^ 2 - t * z)) =
      ∫ x in (0 : ℝ)..π, trigDensity t x := by
  have h := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos
    (a := 0) (b := π) (f := fun x => 2 * cos x) (f' := fun x => 2 * -sin x)
    (g := fun z => semicircleDensity z / (1 + t ^ 2 - t * z))
    (by fun_prop) (fun x _ => (hasDerivAt_cos x).const_mul 2) (fun x hx => by
      rw [min_eq_left pi_pos.le, max_eq_right pi_pos.le] at hx
      linarith [sin_nonneg_of_nonneg_of_le_pi hx.1.le hx.2.le])
  simp only [cos_zero, cos_pi, mul_one, mul_neg] at h
  rw [intervalIntegral.integral_symm, ← h, ← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [Set.uIcc_of_le pi_pos.le] at hx
  have hs : √(4 - (2 * cos x) ^ 2) = 2 * sin x := by
    rw [show 4 - (2 * cos x) ^ 2 = (2 * sin x) ^ 2 by nlinarith [sin_sq_add_cos_sq x],
      Real.sqrt_sq (by linarith [sin_nonneg_of_nonneg_of_le_pi hx.1 hx.2])]
  simp only [Function.comp_apply, semicircleDensity, hs, trigDensity, div_eq_mul_inv, mul_inv]
  ring

private theorem semicircle_unit_disk {t : ℝ} (ht : |t| ≤ 1) :
    (∫ z in (-2 : ℝ)..2, semicircleDensity z / (1 + t ^ 2 - t * z)) = 1 := by
  by_cases h0 : t = 0
  · subst t
    simpa [catalan_zero] using integral_semicircle_pow_even 0
  rw [semicircle_trig]
  rcases ht.eq_or_lt with he | hl
  · have he' : t ^ 2 = 1 := by rw [← sq_abs, he, one_pow]
    have hint : (∫ x in (0 : ℝ)..π, (1 + t * cos x) / π) = 1 := by
      rw [intervalIntegral.integral_div, intervalIntegral.integral_add
        (by exact Continuous.intervalIntegrable (by fun_prop) _ _)
        (by exact Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_cos]
      simp [pi_ne_zero]
    rw [← hint]
    apply intervalIntegral.integral_congr_Ioo_of_le pi_pos.le
    intro x hx
    have hcos : |cos x| < 1 := by
      have hp := sin_pos_of_pos_of_lt_pi hx.1 hx.2
      nlinarith [sq_pos_of_pos hp, sin_sq_add_cos_sq x, sq_abs (cos x)]
    have hp : 0 < 1 + t ^ 2 - t * (2 * cos x) := by
      have h := le_abs_self (t * cos x)
      rw [abs_mul, he] at h
      linarith
    unfold trigDensity
    dsimp only
    rw [div_mul_eq_div_div, div_left_inj₀ pi_ne_zero, div_eq_iff hp.ne']
    linear_combination (cos x ^ 2 * 2 - t * cos x - 1) * he' + 2 * sin_sq_add_cos_sq x
  · have hc : Continuous (trigDensity t) :=
      Continuous.div (by fun_prop) (by fun_prop) fun x =>
        mul_ne_zero (trig_denom hl x).2.ne' pi_ne_zero
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := trigDensity t)
      (fun x _ => trig_deriv hl h0 x)
      (hc.intervalIntegrable 0 π)]
    simp [trigPrimitive, pi_ne_zero]

/-- Exact semicircle Cauchy transform, including the two singular endpoints.
The substitution is monotone and the endpoint integrals use the open interval. -/
theorem semicircle_scalar_cauchy_eq (t : ℝ) :
    (∫ z in (-2 : ℝ)..2, semicircleDensity z / (1 + t ^ 2 - t * z)) =
      if |t| ≤ 1 then 1 else (t ^ 2)⁻¹ := by
  split
  · exact semicircle_unit_disk ‹_›
  · rename_i h
    have hp : 1 < |t| := lt_of_not_ge h
    have hn : t ≠ 0 := by intro he; norm_num [he] at hp
    have hi := semicircle_unit_disk (t := t⁻¹) (by
      rw [abs_inv]; exact inv_le_one_of_one_le₀ hp.le)
    calc
      _ = ∫ z in (-2 : ℝ)..2, (t ^ 2)⁻¹ *
          (semicircleDensity z / (1 + t⁻¹ ^ 2 - t⁻¹ * z)) := by
        apply intervalIntegral.integral_congr
        intro z _
        dsimp only
        rw [show 1 + t⁻¹ ^ 2 - t⁻¹ * z = (1 + t ^ 2 - t * z) / t ^ 2 by
          field_simp; ring, div_div_eq_mul_div]
        field_simp
      _ = _ := by rw [intervalIntegral.integral_const_mul, hi, mul_one]

theorem semicircle_scalar_cauchy (t : ℝ) :
    (∫ z in (-2 : ℝ)..2, semicircleDensity z / (1 + t ^ 2 - t * z)) ≤ 1 := by
  rw [semicircle_scalar_cauchy_eq]
  split
  · exact le_rfl
  · rename_i h
    apply inv_le_one_of_one_le₀
    nlinarith [lt_of_not_ge h, sq_abs t]

/-! ## From scalar compressions to the matrix test -/

section ScalarLaw

/-- The coordinate in the continuous functions on the common spectral interval. -/
@[expose] def vertexCoord : VertexAlgebra := vertexFn id continuousOn_id

variable {Z : VertexAlgebra →ₐ[ℝ] (H →L[ℝ] H)}

/-- In the reduced word representation, compression replaces each continuous
function of the second letter by its expectation. -/
structure ScalarCompression (Z : VertexAlgebra →ₐ[ℝ] (H →L[ℝ] H)) (P : H →L[ℝ] H)
    (τ : (ℝ → ℝ) → ℝ) : Prop where
  symm : ∀ f, SymOp (Z f)
  positive : ∀ f, (∀ z, 0 ≤ f z) → PosOp (Z f)
  trace : ∀ f hf x, ⟪P x, Z (vertexFn f hf) (P x)⟫ = τ f * ⟪P x, P x⟫

/-- Scalar form of the signed projection estimate. Continuity removes the
exceptional values $t=\pm1$ before diagonalization. -/
theorem scalar_projection_bound {τ : (ℝ → ℝ) → ℝ} (hz : ScalarCompression Z P₂ τ)
    (hp : OrthoProj P₂) (hc : ∀ t : ℝ, τ (fun z => (1 + t ^ 2 - t * z)⁻¹) ≤ 1)
    (t : ℝ) (x : H) :
    ⟪x, P₂ x⟫ ≤ (1 + t ^ 2) * ⟪x, x⟫ - t * ⟪x, Z vertexCoord x⟫ := by
  have hd := dense_univ.sdiff_finite (Set.finite_singleton (-1 : ℝ) |>.insert 1)
  refine hd.induction (P := fun r => ⟪x, P₂ x⟫ ≤
    (1 + r ^ 2) * ⟪x, x⟫ - r * ⟪x, Z vertexCoord x⟫) ?_ (isClosed_le
      continuous_const (by fun_prop)) t
  intro r hr
  have hne : |r| ≠ 1 := by
    intro he
    apply hr.2
    rcases le_total 0 r with h | h
    · exact Or.inl ((abs_of_nonneg h).symm.trans he)
    · exact Or.inr (show r = -1 by rw [abs_of_nonpos h] at he; linarith)
  have hd' (z : ℝ) (hz' : z ∈ Set.Icc (-2 : ℝ) 2) : 0 < 1 + r ^ 2 - r * z := by
    have h := le_abs_self (r * z)
    rw [abs_mul] at h
    have hb := mul_le_mul_of_nonneg_left (abs_le.mpr hz') (abs_nonneg r)
    nlinarith only [h, hb, sq_abs r, sq_pos_of_ne_zero (sub_ne_zero.mpr hne)]
  let a : VertexAlgebra := (1 + r ^ 2) • (1 : VertexAlgebra) - r • vertexCoord
  let g := fun z : ℝ => (1 + r ^ 2 - r * z)⁻¹
  have hg : ContinuousOn g (Set.Icc (-2 : ℝ) 2) :=
    ContinuousOn.inv₀ (by fun_prop) fun z h => (hd' z h).ne'
  have hi : a * vertexFn g hg = 1 := by
    ext z
    simpa [a, vertexFn, vertexCoord, g] using! mul_inv_cancel₀ (hd' z z.property).ne'
  have he : Z a (Z (vertexFn g hg) (P₂ x)) = P₂ x := by
    change (Z a * Z (vertexFn g hg)) (P₂ x) = _
    rw [← map_mul, hi, map_one, one_apply_eq_self]
  have hap (z) : 0 ≤ a z := by
    simpa [a, vertexCoord, vertexFn] using (hd' z z.property).le
  have h := gram_square (hz.symm a) (hz.positive a hap)
    x (Z (vertexFn g hg) (P₂ x)) (c := ⟪x, P₂ x⟫) (by
      rw [he, real_inner_comm, hz.trace]
      exact (mul_le_of_le_one_left real_inner_self_nonneg (hc r)).trans_eq
        (by rw [hp.symm, hp.idem])) (by rw [he])
  simpa only [a, map_sub, map_smul, map_one, sub_apply, smul_apply, one_apply_eq_self,
    inner_sub_right, real_inner_smul_right] using h

end ScalarLaw

private theorem normalized_basis (hm : M.PosDef) :
    ∃ W : Matrix (Fin k) (Fin k) ℝ, IsUnit W ∧ Wᴴ * M * W = 1 := by
  obtain ⟨hu, he⟩ := eigenbasis hm.isHermitian
  let U : Matrix (Fin k) (Fin k) ℝ := hm.isHermitian.eigenvectorUnitary
  let r := fun i => √(hm.isHermitian.eigenvalues i)
  have hn (i) : r i ≠ 0 := (sqrt_pos.mpr (hm.eigenvalues_pos i)).ne'
  have h : IsUnit (diagonal fun i => (r i)⁻¹) :=
    isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun i => isUnit_iff_ne_zero.mpr (inv_ne_zero (hn i)))
  refine ⟨U * diagonal (fun i => (r i)⁻¹), hu.mul h, ?_⟩
  rw [conjTranspose_mul, Matrix.mul_assoc _ Uᴴ, Matrix.mul_assoc,
    ← Matrix.mul_assoc (Uᴴ * M),
    he, conjTranspose_eq_transpose_of_trivial (diagonal _),
    diagonal_transpose, diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_one]
  refine congrArg diagonal (funext fun i => ?_)
  have hi : r i ^ 2 = hm.isHermitian.eigenvalues i := sq_sqrt (hm.eigenvalues_pos i).le
  rw [← hi]
  field_simp [hn i]

/-- Simultaneous reduction of the three scalar coefficient matrices. -/
theorem matrix_test_basis {J : Matrix (Fin k) (Fin k) ℝ} (hm : M.PosDef) (hj : J.IsHermitian) :
    ∃ (U : Matrix (Fin k) (Fin k) ℝ) (t : Fin k → ℝ), IsUnit U ∧
      Uᴴ * M⁻¹ * U = 1 ∧ Uᴴ * J * U = diagonal t ∧
      Uᴴ * (J * M * J) * U = diagonal (fun i => t i ^ 2) := by
  obtain ⟨W, hw, he⟩ := normalized_basis hm.inv
  have hc := isHermitian_conjTranspose_mul_mul W hj
  obtain ⟨hv, hvj⟩ := eigenbasis hc
  let V : Matrix (Fin k) (Fin k) ℝ := hc.eigenvectorUnitary
  let U := W * V
  have hu : IsUnit U := hw.mul hv
  have ha : Uᴴ * M⁻¹ * U = 1 := by
    have h : Vᴴ * V = 1 := Unitary.coe_star_mul_self hc.eigenvectorUnitary
    calc
      _ = Vᴴ * (Wᴴ * M⁻¹ * W) * V := by simp only [U, conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [he, Matrix.mul_one, h]
  have hb : Uᴴ * J * U = diagonal hc.eigenvalues := by
    rw [← hvj]
    simp only [U, V, conjTranspose_mul, Matrix.mul_assoc]
  have hM : M = U * Uᴴ := by
    apply hm.inv.isUnit.mul_right_cancel
    apply hu.mul_right_cancel
    rw [Matrix.mul_assoc U Uᴴ, Matrix.mul_assoc U (Uᴴ * M⁻¹), ha, Matrix.mul_one,
      Matrix.mul_nonsing_inv _ (M.isUnit_iff_isUnit_det.mp hm.isUnit), Matrix.one_mul]
  refine ⟨U, hc.eigenvalues, hu, ha, hb, ?_⟩
  calc
    _ = (Uᴴ * J * U) * (Uᴴ * J * U) := by simp only [hM, Matrix.mul_assoc]
    _ = _ := by rw [hb, diagonal_mul_diagonal]; simp [sq]

/-- Diagonalize the scalar pencil and sum the individual form inequalities. -/
theorem matrix_projection_bound {J : Matrix (Fin k) (Fin k) ℝ}
    (hm : M.PosDef) (hj : J.IsHermitian) {Z : H →L[ℝ] H}
    (hz : ∀ (t : ℝ) x, ⟪x, P₂ x⟫ ≤ (1 + t ^ 2) * ⟪x, x⟫ - t * ⟪x, Z x⟫)
    (v : Column k H) :
    ⟪v, matrixLift M⁻¹ (diagAct P₂ v)⟫ ≤ ⟪v, matrixLift M⁻¹ v⟫ -
      ⟪v, matrixLift J (diagAct Z v) - matrixLift (J * M * J) v⟫ := by
  obtain ⟨U, t, hu, ha, hb, hc⟩ := matrix_test_basis hm hj
  obtain ⟨w, rfl⟩ : ∃ w, v = matrixLift U w := ⟨_, (matrixLift_inv hu v).symm⟩
  rw [inner_sub_right, matrixLift_comm, matrixLift_comm, lift_congr, lift_congr,
    lift_congr, lift_congr, ha, hb, hc, matrixLift_one, matrixLift_one, lift_diag, lift_diag,
    PiLp.inner_apply, PiLp.inner_apply, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  change ⟪w i, P₂ (w i)⟫ ≤
    ⟪w i, w i⟫ - (t i * ⟪w i, Z (w i)⟫ - t i ^ 2 * ⟪w i, w i⟫)
  linarith only [hz (t i) (w i)]

/-! ## The row $(I,D_1)$ -/

/-- Two-source row. -/
@[expose] def sourceRow (X : H →L[ℝ] H) (v : Column 2 H) := v 0 + X (v 1)

/-- Adjoint column for a symmetric letter. -/
@[expose] def sourceCol (X : H →L[ℝ] H) (x : H) : Column 2 H :=
  WithLp.toLp 2 ![x, X x]

theorem source_adjoint {X : H →L[ℝ] H} (hx : SymOp X) (v : Column 2 H) (x : H) :
    ⟪sourceRow X v, x⟫ = ⟪v, sourceCol X x⟫ := by
  simp [sourceRow, sourceCol, inner_add_left, hx _ _, PiLp.inner_apply, Fin.sum_univ_two]

/-- Coordinate exchange. -/
@[expose] def swapPair : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

private theorem swap_symm : swapPair.IsHermitian := by
  rw [isHermitian_iff_isSymm]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The first precision of Corollary 11.4 (`cor:matrix`). -/
@[expose] def matrixPrecision (u : ℝ) (D₀ D₁ : H →L[ℝ] H)
    (M : Matrix (Fin 2) (Fin 2) ℝ) (x : H) :=
  u • x - D₀ x - sourceRow D₁ (matrixLift (swapPair * M * swapPair) (sourceCol D₁ x))

section MatrixTest

variable {Z : VertexAlgebra →ₐ[ℝ] (H →L[ℝ] H)} {D₀ D₁ : H →L[ℝ] H}
  {N : Matrix (Fin 2) (Fin 2) ℝ} {u : ℝ}

private theorem precision_symm (h₀ : SymOp D₀) (h₁ : SymOp D₁) (hm : N.PosDef) :
    SymOp (matrixPrecision u D₀ D₁ N) := by
  have hj := isHermitian_conjTranspose_mul_mul swapPair hm.isHermitian
  rw [swap_symm.eq] at hj
  intro x y
  simp only [matrixPrecision, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, h₀ _ _, source_adjoint h₁]
  rw [matrixLift_symm hj _ _, real_inner_comm (sourceRow D₁ _), source_adjoint h₁,
    real_inner_comm (sourceCol D₁ x)]

private theorem swap_cross (Z X : H →L[ℝ] H) (hx : SymOp X) (x : H) :
    ⟪sourceCol X x, matrixLift swapPair (diagAct Z (sourceCol X x))⟫ =
      ⟪x, Z (X x) + X (Z x)⟫ := by
  rw [inner_add_right, ← hx]
  simp [PiLp.inner_apply, matrixLift, diagAct, sourceCol, swapPair, Fin.sum_univ_two]

/-- Corollary 11.4 (`cor:matrix`). The first alternative is the standard semicircle. The second
allows any symmetric law with the stated support and second moment. -/
theorem free_semicircle_matrix_test (h₁ : OrthoProj P₁) (h₂ : OrthoProj P₂)
    (hcover : ∀ x, ⟪x, (1 - P₂) x⟫ ≤ ⟪x, P₁ x⟫)
    (hm : N.PosDef) (h₀ : SymOp D₀) (hd : SymOp D₁)
    (hp : PosOp (matrixPrecision u D₀ D₁ N))
    (ha : ∀ x, matrixPrecision u D₀ D₁ N (Ainv x) = x)
    (hinner : ∀ v, let w := diagAct P₁ v
      ⟪sourceRow D₁ w, Ainv (sourceRow D₁ w)⟫ ≤ ⟪w, matrixLift N w⟫)
    (hlaw : ScalarCompression Z P₂ (fun f => ∫ z in (-2 : ℝ)..2, semicircleDensity z * f z) ∨
      ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ.map (fun z => -z) = μ ∧
        (∀ᵐ z ∂μ, z ^ 2 ≤ 2) ∧ (∫ z, z ^ 2 ∂μ) ≤ 1 ∧
        ScalarCompression Z P₂ (fun f => ∫ z, f z ∂μ)) (x : H) :
    ⟪x, D₀ x + Z vertexCoord (D₁ x) + D₁ (Z vertexCoord x)⟫ ≤ u * ⟪x, x⟫ := by
  have hz (t : ℝ) (y : H) :
      ⟪y, P₂ y⟫ ≤ (1 + t ^ 2) * ⟪y, y⟫ - t * ⟪y, Z vertexCoord y⟫ := by
    rcases hlaw with h | ⟨μ, hi, hs, hr, hv, h⟩
    · exact scalar_projection_bound h h₂ (fun r => by
        simpa only [div_eq_mul_inv] using semicircle_scalar_cauchy r) t y
    · exact scalar_projection_bound h h₂ (cor_matrix_scalar_cauchy hs hr hv) t y
  have h := two_projections_of_form h₁ hm hcover (precision_symm h₀ hd hm) hp ha
    (source_adjoint hd) hinner (matrix_projection_bound hm swap_symm hz) x
  rw [inner_sub_right, swap_cross _ _ hd, matrixPrecision, inner_sub_right, inner_sub_right,
    real_inner_smul_right, real_inner_comm (sourceRow D₁ _), source_adjoint hd,
    real_inner_comm (sourceCol D₁ x), inner_add_right] at h
  rw [inner_add_right, inner_add_right]
  linarith only [h]

end MatrixTest

/-! ## The two weighted face tests -/

open WeightedInverse

/-- Matrix-valued functions of the outer letter. -/
abbrev VertexMatrix := Matrix (Fin 2) (Fin 2) VertexAlgebra

/-- Pointwise evaluation on the spectral interval. -/
@[expose] def vertexMatrixAt (N : VertexMatrix) (z : Set.Icc (-2 : ℝ) 2) :
    Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j => N i j z

/-- Matrix action of the continuous functions in a Hilbert space representation. -/
@[expose] def vertexAction (Z : VertexAlgebra →ₐ[ℝ] (H →L[ℝ] H))
    (N : VertexMatrix) (x : Column 2 H) : Column 2 H :=
  WithLp.toLp 2 fun i => ∑ j, Z (N i j) (x j)

/-- The spectral representation and the reduced word compression identity.
The matrix expectation is applied only to functions continuous on the support. -/
structure VertexCompression (Z : VertexAlgebra →ₐ[ℝ] (H →L[ℝ] H)) (P : H →L[ℝ] H)
    (s : Set (Set.Icc (-2 : ℝ) 2))
    (τ : (ℝ → Matrix (Fin 2) (Fin 2) ℝ) → Matrix (Fin 2) (Fin 2) ℝ) : Prop where
  symm : ∀ f, SymOp (Z f)
  positive : ∀ f, (∀ z ∈ s, 0 ≤ f z) → PosOp (Z f)
  support : ∀ f g : VertexAlgebra, Set.EqOn f g s → Z f = Z g
  trace : ∀ N (L : ℝ → Matrix (Fin 2) (Fin 2) ℝ), (∀ z ∈ s, vertexMatrixAt N z = L z) → ∀ v,
    let w := diagAct P v
    ⟪w, vertexAction Z N w⟫ = ⟪w, matrixLift (τ L) w⟫

section Faces

variable {Z : VertexAlgebra →ₐ[ℝ] (H →L[ℝ] H)} {X B B₀ : H →L[ℝ] H}
  {s : Set (Set.Icc (-2 : ℝ) 2)}
  {τ : (ℝ → Matrix (Fin 2) (Fin 2) ℝ) → Matrix (Fin 2) (Fin 2) ℝ}

private theorem vertexAction_mul (N L : VertexMatrix) (x : Column 2 H) :
    vertexAction Z (N * L) x = vertexAction Z N (vertexAction Z L x) := by
  ext i
  simp only [vertexAction, WithLp.ofLp_toLp, Matrix.mul_apply, map_sum, map_mul,
    _root_.sum_apply, mul_apply_eq_comp]
  rw [Finset.sum_comm]

private theorem vertexAction_one (hz : VertexCompression Z P₂ s τ)
    {N : VertexMatrix} (hn : ∀ z ∈ s, vertexMatrixAt N z = 1) (x : Column 2 H) :
    vertexAction Z N x = x := by
  have he (i j : Fin 2) : Z (N i j) = Z ((1 : VertexMatrix) i j) := by
    apply hz.support
    intro z hz'
    have h := congrArg (fun M => M i j) (hn z hz')
    by_cases h' : i = j <;> simpa [vertexMatrixAt, Matrix.one_apply, h'] using h
  ext i
  fin_cases i <;> simp [vertexAction, he, Matrix.one_apply, apply_ite Z]

/-- Extend the inverse entries across gaps in the spectral support.
Only their restrictions to the support affect the operator. -/
private theorem vertex_inverse (hz : VertexCompression Z P₂ s τ) (hs : IsClosed s)
    {N : VertexMatrix} (hn : ∀ z ∈ s, (vertexMatrixAt N z).PosDef) :
    ∃ L : VertexMatrix, (∀ z ∈ s, vertexMatrixAt L z = (vertexMatrixAt N z)⁻¹) ∧
      ∀ x, vertexAction Z N (vertexAction Z L x) = x := by
  have hc : Continuous (fun z : s => vertexMatrixAt N z) :=
    continuous_pi fun i => continuous_pi fun j => (N i j).continuous.comp continuous_subtypeVal
  have hi : Continuous (fun z : s => (vertexMatrixAt N z)⁻¹) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    exact (continuousAt_matrix_inv (vertexMatrixAt N z) (by
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ (hn z z.property).det_pos.ne')).comp
        (f := fun u : s => vertexMatrixAt N u) (x := z) hc.continuousAt
  have hex (i j : Fin 2) : ∃ f : VertexAlgebra,
      ∀ z ∈ s, f z = (vertexMatrixAt N z)⁻¹ i j := by
    let g : C(s, ℝ) := ⟨fun z => (vertexMatrixAt N z)⁻¹ i j,
      (continuous_apply j).comp ((continuous_apply i).comp hi)⟩
    obtain ⟨f, hf⟩ := g.exists_restrict_eq hs
    exact ⟨f, fun z h => DFunLike.congr_fun hf ⟨z, h⟩⟩
  choose f hf using hex
  let L : VertexMatrix := Matrix.of f
  have he (z) (h : z ∈ s) : vertexMatrixAt L z = (vertexMatrixAt N z)⁻¹ := by
    ext i j
    exact hf i j z h
  refine ⟨L, he, fun x => ?_⟩
  rw [← vertexAction_mul]
  apply vertexAction_one hz
  intro z h
  have hm : vertexMatrixAt (N * L) z = vertexMatrixAt N z * vertexMatrixAt L z := by
    ext i j
    simp [vertexMatrixAt, Matrix.mul_apply, Fin.sum_univ_two]
  rw [hm, he z h, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hn z h).det_pos.ne')]

private theorem pair_pos_def {a b d : ℝ} (ha : 0 < a) (hd : 0 < a * d - b ^ 2) :
    (!![a, b; b, d] : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
  apply PosDef.of_dotProduct_mulVec_pos
  · rw [isHermitian_iff_isSymm]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  intro v hv
  have hp : 0 < (a * v 0 + b * v 1) ^ 2 + (a * d - b ^ 2) * v 1 ^ 2 := by
    by_cases h : v 1 = 0
    · have h₀ : v 0 ≠ 0 := by
        intro hz
        apply hv
        ext i
        fin_cases i
        · exact hz
        · exact h
      simpa [h] using sq_pos_of_ne_zero (mul_ne_zero ha.ne' h₀)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hd (sq_pos_of_ne_zero h))
  apply pos_of_mul_pos_right _ ha.le
  simp [star_trivial, mulVec, dotProduct, Fin.sum_univ_two]
  linarith only [hp]

theorem weighted_moment_posDef : weighted.M.PosDef := by
  apply pair_pos_def
  all_goals norm_num [weighted, moment, VertexFiber.m0, VertexFiber.m1, VertexFiber.m2,
    VertexFiber.gam, VertexFiber.eta]

theorem semiweight_moment_posDef : semiweight.M.PosDef := by
  apply pair_pos_def
  all_goals norm_num [semiweight, moment, Degree8.m0, Degree8.m1, Degree8.m2,
    Degree8.gam, Degree8.eta]

/-- The precision $M^{-1}-G$ as a matrix of continuous functions. -/
@[expose] def facePencil (p : Test) : VertexMatrix :=
  let a := (p.M⁻¹ 0 0 - p.z + p.g / 4) • (1 : VertexAlgebra) - p.face.diagonal
  let b := (p.M⁻¹ 0 1 + p.lam / 2) • (1 : VertexAlgebra) - p.face.offDiag
  !![a, b; b, p.D • (1 : VertexAlgebra)]

theorem facePencil_at (p : Test) (z : Set.Icc (-2 : ℝ) 2) :
    vertexMatrixAt (facePencil p) z = p.Q z := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [vertexMatrixAt, facePencil, Test.Q, Test.A, Test.B, FaceTest.diagonal,
      FaceTest.offDiag, vertexFn] <;> rfl

private theorem pencil_action_symm (hz : VertexCompression Z P₂ s τ) (p : Test) :
    SymOp (vertexAction Z (facePencil p)) := by
  intro x y
  simp only [PiLp.inner_apply, vertexAction, Fin.sum_univ_two, inner_add_left, inner_add_right,
    hz.symm _ _ _]
  simp [facePencil]
  ring

private theorem pencil_action_pos (hz : VertexCompression Z P₂ s τ) (p : Test)
    (hd : 0 < p.D) (hq : ∀ z ∈ s, (p.Q z).PosDef) :
    PosOp (vertexAction Z (facePencil p)) := by
  let a := facePencil p 0 0
  let b := facePencil p 0 1
  have hdet : PosOp (Z (p.D • a - b * b)) := by
    apply hz.positive
    intro z h
    have hp := (hq z h).det_pos.le
    rw [← facePencil_at, Matrix.det_fin_two] at hp
    change 0 ≤ a z * (p.D • (1 : VertexAlgebra)) z - b z * b z at hp
    simpa [mul_comm] using hp
  intro v
  have hs := real_inner_self_nonneg (x := Z b (v 0) + p.D • v 1)
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    hz.symm b _ _, map_smul] at hs
  have he := hdet (v 0)
  rw [map_sub, map_smul, map_mul, sub_apply, smul_apply, mul_apply_eq_comp,
    inner_sub_right, real_inner_smul_right] at he
  apply nonneg_of_mul_nonneg_right _ hd
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  change 0 ≤ p.D * (⟪v 0, ∑ j, Z (facePencil p 0 j) (v j)⟫ +
    ⟪v 1, ∑ j, Z (facePencil p 1 j) (v j)⟫)
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  change 0 ≤ p.D * (⟪v 0, Z a (v 0) + Z b (v 1)⟫ +
    ⟪v 1, Z b (v 0) + Z (p.D • (1 : VertexAlgebra)) (v 1)⟫)
  rw [map_smul, map_one, smul_apply, one_apply_eq_self, inner_add_right, inner_add_right,
    real_inner_smul_right]
  linarith only [hs, he]

/-- Vector state, with no normalization needed for the order argument. -/
@[expose] def vectorState (ξ : H) : (H →L[ℝ] H) →ₗ[ℝ] ℝ where
  toFun T := ⟪ξ, T ξ⟫
  map_add' _ _ := by rw [add_apply, inner_add_right]
  map_smul' _ _ := by rw [smul_apply, real_inner_smul_right]; rfl

/-- The inner precision with the primed parameters in the weighted test. -/
@[expose] def facePrecision (p : Test) (X B : H →L[ℝ] H) : H →L[ℝ] H :=
  p.z • (1 : H →L[ℝ] H) - B - p.lam • X

/-- Second-factor matrix in the coordinates of the face test. -/
@[expose] def faceMatrix (p : Test) (Z : VertexAlgebra →ₐ[ℝ] (H →L[ℝ] H))
    (v : Column 2 H) : Column 2 H :=
  let a := (p.z - p.g / 4) • (1 : H →L[ℝ] H) + Z p.face.diagonal
  let b := Z p.face.offDiag - (p.lam / 2) • (1 : H →L[ℝ] H)
  WithLp.toLp 2 ![a (v 0) + b (v 1), b (v 0) + p.g • v 1]

private theorem faceMatrix_sub (p : Test) (hm : p.M.PosDef) (v : Column 2 H) :
    vertexAction Z (facePencil p) v = matrixLift p.M⁻¹ v - faceMatrix p Z v := by
  have he : p.M⁻¹ 1 0 = p.M⁻¹ 0 1 := by
    simpa using congrArg (fun M => M 0 1) hm.inv.isHermitian.eq
  ext i
  fin_cases i <;>
    simp [vertexAction, facePencil, Test.D, matrixLift, faceMatrix, Fin.sum_univ_two, he,
      sub_smul, add_smul] <;> abel

private theorem face_sandwich_state (p : Test) (ξ : H) (hx : SymOp X)
    (hf : SymOp (Z (vertexFn p.face.f p.face.hf))) :
    let x := Z (vertexFn p.face.f p.face.hf) ξ
    vectorState ξ (-p.face.sandwich Z X B p.z p.lam p.g) =
      ⟪x, facePrecision p X B x⟫ - ⟪sourceCol X x, faceMatrix p Z (sourceCol X x)⟫ := by
  dsimp only
  rw [real_inner_comm (faceMatrix p Z _), ← source_adjoint hx,
    real_inner_comm _ (sourceRow X _)]
  simp only [vectorState, LinearMap.coe_mk, AddHom.coe_mk, FaceTest.sandwich,
    neg_apply, inner_neg_right, mul_apply_eq_comp, ← hf ξ _, facePrecision, sourceRow,
    faceMatrix, sourceCol, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    add_apply, sub_apply, smul_apply, one_apply_eq_self, map_add, inner_sub_right,
    inner_add_right]
  ring

/-- The matrix certificate and the first compression give positivity on
every sandwiched vector state. -/
theorem face_hpos_of_two_projections (p : Test) (hm : p.M.PosDef)
    (hs : IsClosed s) (hz : VertexCompression Z P₂ s τ)
    (hd : 0 < p.D) (hq : ∀ z ∈ s, (p.Q z).PosDef)
    (ht : (p.M - τ (fun z => (p.Q z)⁻¹)).PosDef)
    (h₁ : OrthoProj P₁) (h₂ : OrthoProj P₂)
    (hcover : ∀ x, ⟪x, (1 - P₂) x⟫ ≤ ⟪x, P₁ x⟫)
    (hx : SymOp X) (hb : SymOp B) (hp : PosOp (facePrecision p X B))
    (ha : ∀ x, facePrecision p X B (Ainv x) = x)
    (hinner : ∀ v, let w := diagAct P₁ v
      ⟪sourceRow X w, Ainv (sourceRow X w)⟫ ≤ ⟪w, matrixLift p.M w⟫) (ξ : H) :
    0 ≤ vectorState ξ (-p.face.sandwich Z X B p.z p.lam p.g) := by
  obtain ⟨N, hn, hi⟩ := vertex_inverse hz hs (N := facePencil p) (fun z h => by
    rw [facePencil_at]
    exact hq z h)
  have houter (v : Column 2 H) : let w := diagAct P₂ v
      ⟪w, vertexAction Z N w⟫ ≤ ⟪w, matrixLift p.M w⟫ := by
    exact (hz.trace N (fun z => (p.Q z)⁻¹) (fun z h => by
      rw [hn z h, facePencil_at]) v).trans_le (matrixLift_le ht.posSemidef _)
  have hsym : SymOp (facePrecision p X B) := by
    intro x y
    simp only [facePrecision, sub_apply, smul_apply, one_apply_eq_self, inner_sub_left,
      inner_sub_right, real_inner_smul_left, real_inner_smul_right, hx _ _, hb _ _]
  rw [face_sandwich_state p ξ hx (hz.symm _), sub_nonneg]
  exact two_projections_free_product h₁ h₂ hcover hm hsym hp ha (source_adjoint hx) hinner
    (faceMatrix_sub p hm) (pencil_action_symm hz p) (pencil_action_pos hz p hd hq) hi houter _

/-- Cubic outer-root matrix expectation in the certificate coordinates. -/
@[expose] def outerRootTrace (L : ℝ → Matrix (Fin 2) (Fin 2) ℝ) :=
  ∫ u in (0 : ℝ)..1, (6 * √3 / π * rootWeight u) • (L (-rootRight u) + L (rootRight u))

/-- Standard semicircle matrix expectation. -/
@[expose] def semicircleTrace (L : ℝ → Matrix (Fin 2) (Fin 2) ℝ) :=
  ∫ z in (-2 : ℝ)..2, semicircleDensity z • L z

/-- Row 9. The second inverse test comes from the cubic outer-root certificate. -/
theorem weighted_hpos_of_two_projections
    (hz : VertexCompression Z P₂ {z | 1 ≤ |(z : ℝ)|} outerRootTrace)
    (h₁ : OrthoProj P₁) (h₂ : OrthoProj P₂)
    (hcover : ∀ x, ⟪x, (1 - P₂) x⟫ ≤ ⟪x, P₁ x⟫)
    (hx : SymOp X) (hb : SymOp B) (hp : PosOp (facePrecision weighted X B))
    (ha : ∀ x, facePrecision weighted X B (Ainv x) = x)
    (hinner : ∀ v, let w := diagAct P₁ v
      ⟪sourceRow X w, Ainv (sourceRow X w)⟫ ≤ ⟪w, matrixLift weighted.M w⟫) (ξ : H) :
    0 ≤ vectorState ξ (-weightedFaceTest.sandwich Z X B weighted.z weighted.lam
      (weightedData.g / (weightedData.D : ℝ))) := by
  have hd := (weighted_pointwise (u := 0) (s := 1) ⟨le_rfl, zero_le_one⟩ (.inr rfl)).1
  exact face_hpos_of_two_projections weighted weighted_moment_posDef
    (isClosed_le continuous_const continuous_subtypeVal.abs) hz hd
    (fun z h => weighted_Q_posDef ⟨h, abs_le.mpr z.property⟩) weighted_outerRoot_posDef
    h₁ h₂ hcover hx hb hp ha hinner ξ

/-- Row 11. The second inverse test comes from the semicircle certificate. -/
theorem semiweight_hpos_of_two_projections
    (hz : VertexCompression Z P₂ Set.univ semicircleTrace)
    (h₁ : OrthoProj P₁) (h₂ : OrthoProj P₂)
    (hcover : ∀ x, ⟪x, (1 - P₂) x⟫ ≤ ⟪x, P₁ x⟫)
    (hx : SymOp X) (hb : SymOp B) (hp : PosOp (facePrecision semiweight X B))
    (ha : ∀ x, facePrecision semiweight X B (Ainv x) = x)
    (hinner : ∀ v, let w := diagAct P₁ v
      ⟪sourceRow X w, Ainv (sourceRow X w)⟫ ≤ ⟪w, matrixLift semiweight.M w⟫) (ξ : H) :
    0 ≤ vectorState ξ (-semiweightFaceTest.sandwich Z X B semiweight.z semiweight.lam
      (semiweightData.g / (semiweightData.D : ℝ))) := by
  have hd := (semiweight_pointwise (u := 0) (s := 1) ⟨le_rfl, zero_le_one⟩ (.inr rfl)).1
  exact face_hpos_of_two_projections semiweight semiweight_moment_posDef isClosed_univ hz hd
    (fun z _ => semiweight_Q_posDef z.property) semiweight_semicircle_posDef
    h₁ h₂ hcover hx hb hp ha hinner ξ

/-- Operator quadratic-form positivity of the Row 9 projection slack. -/
theorem weighted_sandwich_posOp
    (hz : VertexCompression Z P₂ {z | 1 ≤ |(z : ℝ)|} outerRootTrace)
    (h₁ : OrthoProj P₁) (h₂ : OrthoProj P₂)
    (hcover : ∀ x, ⟪x, (1 - P₂) x⟫ ≤ ⟪x, P₁ x⟫)
    (hx : SymOp X) (hb : SymOp B) (hp : PosOp (facePrecision weighted X B))
    (ha : ∀ x, facePrecision weighted X B (Ainv x) = x)
    (hinner : ∀ v, let w := diagAct P₁ v
      ⟪sourceRow X w, Ainv (sourceRow X w)⟫ ≤ ⟪w, matrixLift weighted.M w⟫) :
    PosOp (-weightedFaceTest.sandwich Z X B weighted.z weighted.lam
      (weightedData.g / (weightedData.D : ℝ))) := fun ξ =>
  weighted_hpos_of_two_projections hz h₁ h₂ hcover hx hb hp ha hinner ξ

/-- Operator quadratic-form positivity of the Row 11 projection slack. -/
theorem semiweight_sandwich_posOp
    (hz : VertexCompression Z P₂ Set.univ semicircleTrace)
    (h₁ : OrthoProj P₁) (h₂ : OrthoProj P₂)
    (hcover : ∀ x, ⟪x, (1 - P₂) x⟫ ≤ ⟪x, P₁ x⟫)
    (hx : SymOp X) (hb : SymOp B) (hp : PosOp (facePrecision semiweight X B))
    (ha : ∀ x, facePrecision semiweight X B (Ainv x) = x)
    (hinner : ∀ v, let w := diagAct P₁ v
      ⟪sourceRow X w, Ainv (sourceRow X w)⟫ ≤ ⟪w, matrixLift semiweight.M w⟫) :
    PosOp (-semiweightFaceTest.sandwich Z X B semiweight.z semiweight.lam
      (semiweightData.g / (semiweightData.D : ℝ))) := fun ξ =>
  semiweight_hpos_of_two_projections hz h₁ h₂ hcover hx hb hp ha hinner ξ

variable {μ : Measure ℝ} {ν : Measure (Fin 5 → ℝ)} [IsProbabilityMeasure μ]
  [IsProbabilityMeasure ν] {ρ : (H →L[ℝ] H) →ₗ[ℝ] ℝ}

/-- Row 9 with the projection slack discharged for any positive linear functional `ρ` on the
represented operator algebra (not restricted to a vector state). -/
theorem weighted_two_projections_contradiction
    (hz : VertexCompression Z P₂ {z | 1 ≤ |(z : ℝ)|} outerRootTrace)
    (h₁ : OrthoProj P₁) (h₂ : OrthoProj P₂)
    (hcover : ∀ x, ⟪x, (1 - P₂) x⟫ ≤ ⟪x, P₁ x⟫)
    (hx : SymOp X) (hb : SymOp B) (hp : PosOp (facePrecision weighted X B))
    (ha : ∀ x, facePrecision weighted X B (Ainv x) = x)
    (hinner : ∀ v, let w := diagAct P₁ v
      ⟪sourceRow X w, Ainv (sourceRow X w)⟫ ≤ ⟪w, matrixLift weighted.M w⟫)
    (hρpos : ∀ T : H →L[ℝ] H, PosOp T → 0 ≤ ρ T)
    (law : CliqueFaceLaw μ (65785 / 100000)) (faces : ExchangeableFaces μ ν)
    (hρ : FaceIdentities μ ν (65785 / 100000) ρ Z X B₀ B)
    (hX : X * X = (1 / 4 : ℝ) • (1 : H →L[ℝ] H) + B₀) : False :=
  weighted_projection_contradiction law faces hρ hX
    (hρpos _ (weighted_sandwich_posOp hz h₁ h₂ hcover hx hb hp ha hinner))

/-- Row 11 with the projection slack discharged for any positive linear functional `ρ` on the
represented operator algebra (not restricted to a vector state). -/
theorem semiweight_two_projections_contradiction
    (hz : VertexCompression Z P₂ Set.univ semicircleTrace)
    (h₁ : OrthoProj P₁) (h₂ : OrthoProj P₂)
    (hcover : ∀ x, ⟪x, (1 - P₂) x⟫ ≤ ⟪x, P₁ x⟫)
    (hx : SymOp X) (hb : SymOp B) (hp : PosOp (facePrecision semiweight X B))
    (ha : ∀ x, facePrecision semiweight X B (Ainv x) = x)
    (hinner : ∀ v, let w := diagAct P₁ v
      ⟪sourceRow X w, Ainv (sourceRow X w)⟫ ≤ ⟪w, matrixLift semiweight.M w⟫)
    (hρpos : ∀ T : H →L[ℝ] H, PosOp T → 0 ≤ ρ T)
    (law : CliqueFaceLaw μ (63299 / 100000)) (faces : ExchangeableFaces μ ν)
    (hρ : FaceIdentities μ ν (63299 / 100000) ρ Z X B₀ B)
    (hX : X * X = (1 / 4 : ℝ) • (1 : H →L[ℝ] H) + B₀) : False :=
  semiweight_projection_contradiction law faces hρ hX
    (hρpos _ (semiweight_sandwich_posOp hz h₁ h₂ hcover hx hb hp ha hinner))

end Faces

end Paley.Tree
