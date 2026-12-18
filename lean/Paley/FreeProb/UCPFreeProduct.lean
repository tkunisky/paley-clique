/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.FreeProb.FockSemicircle
public import Paley.Tree.DilationAndSemiCert
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.Matrix.Order
import Paley.Spectral.ProjectiveChart

/-!
# Schwarz inequalities and reduced free products

The frame estimate works with an arbitrary real Hilbert space at the source.
The word model uses two decompositions of the same Hilbert sum, one for each
choice of the factor acting on the left.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.FreeProb

open Paley.Tree ContinuousLinearMap
open scoped RealInnerProductSpace

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

/-- Unital, adjoint-preserving and positive on two-by-two block quadratic forms.
Only the second amplification of a completely positive map is needed here. -/
structure UCP2 (H K : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K] where
  map : (H →L[ℝ] H) →ₗ[ℝ] (K →L[ℝ] K)
  unital : map 1 = 1
  adjoint : ∀ T, map T.adjoint = (map T).adjoint
  pos2 : ∀ A B C D, (∀ x y : H,
    0 ≤ ⟪x, A x⟫ + ⟪x, B y⟫ + ⟪y, C x⟫ + ⟪y, D y⟫) →
    ∀ u v : K, 0 ≤ ⟪u, map A u⟫ + ⟪u, map B v⟫ + ⟪v, map C u⟫ + ⟪v, map D v⟫

instance : CoeFun (UCP2 H K) fun _ => (H →L[ℝ] H) → (K →L[ℝ] K) :=
  ⟨fun Φ => Φ.map⟩

variable (Φ : UCP2 H K)

theorem UCP2.positive {T : H →L[ℝ] H} (h : PosOp T) : PosOp (Φ T) := by
  intro u
  simpa using Φ.pos2 T 0 0 0 (by simpa [PosOp] using h) u 0

theorem UCP2.map_star (T : H →L[ℝ] H) : Φ (star T) = star (Φ T) :=
  Φ.adjoint T

theorem UCP2.map_selfAdjoint {T : H →L[ℝ] H} (h : IsSelfAdjoint T) :
    IsSelfAdjoint (Φ T) :=
  (Φ.map_star T).symm.trans (congrArg Φ.map h)

theorem UCP2.map_positive {T : H →L[ℝ] H} (h : T.IsPositive) : (Φ T).IsPositive := by
  refine (isPositive_iff' _).mpr ⟨Φ.map_selfAdjoint h.isSelfAdjoint, fun x => ?_⟩
  rw [real_inner_comm]
  exact Φ.positive h.inner_nonneg_right x

/-- Test the Gram block of the row $(1,T)$ at $(-Φ(T)u,u)$. -/
theorem kadison_schwarz (T : H →L[ℝ] H) (u : K) :
    ‖Φ T u‖ ^ 2 ≤ ⟪u, Φ (T.adjoint * T) u⟫ := by
  have h := Φ.pos2 1 T T.adjoint (T.adjoint * T) (fun x y => by
    simpa only [one_apply_eq_self, mul_apply_eq_comp, adjoint_inner_right, inner_add_left,
      inner_add_right, real_inner_comm (T y) x, add_assoc] using
        real_inner_self_nonneg (x := x + T y)) (-(Φ T u)) u
  rw [Φ.unital, Φ.adjoint, one_apply_eq_self, adjoint_inner_right, inner_neg_left,
    inner_neg_right, inner_neg_left, real_inner_self_eq_norm_sq] at h
  linarith only [h]

theorem kadison_schwarz_form (T : H →L[ℝ] H) (u : K) :
    ⟪u, ((Φ T).adjoint * Φ T) u⟫ ≤ ⟪u, Φ (T.adjoint * T) u⟫ := by
  rw [mul_apply_eq_comp, adjoint_inner_right, real_inner_self_eq_norm_sq]
  exact kadison_schwarz Φ T u

theorem UCP2.schwarz_square {T : H →L[ℝ] H} (h : IsSelfAdjoint T) :
    (Φ (T ^ 2) - (Φ T) ^ 2).IsPositive := by
  refine (isPositive_iff' _).mpr
    ⟨(Φ.map_selfAdjoint (h.pow 2)).sub ((Φ.map_selfAdjoint h).pow 2), fun x => ?_⟩
  rw [real_inner_comm, sub_apply, inner_sub_right, sub_nonneg]
  simpa only [← star_eq_adjoint, h.star_eq, (Φ.map_selfAdjoint h).star_eq, sq] using
    kadison_schwarz_form Φ T x

/-- Compression by an isometry, with no restriction on the multiplicity. -/
def stinespring_ucp2 (V : K →L[ℝ] H) (hV : V.adjoint.comp V = 1) : UCP2 H K where
  map :=
    { toFun := fun T => V.adjoint.comp (T.comp V)
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
  unital := hV
  adjoint T := by simp [adjoint_comp, comp_assoc]
  pos2 A B C D h u v := by
    simpa only [LinearMap.coe_mk, AddHom.coe_mk, comp_apply, adjoint_inner_right] using
      h (V u) (V v)

/-- A finite probability mixture of unital two-positive maps. -/
def UCP2.mixture {ι : Type*} [Fintype ι] (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : ∑ i, w i = 1) (Ψ : ι → UCP2 H K) : UCP2 H K where
  map := ∑ i, w i • (Ψ i).map
  unital := by simp only [LinearMap.sum_apply, LinearMap.smul_apply, UCP2.unital,
    ← Finset.sum_smul, hs, one_smul]
  adjoint T := by
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, UCP2.map_star, ← star_eq_adjoint,
      star_sum, star_smul, star_trivial]
  pos2 A B C D h u v := by
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, sum_apply, smul_apply,
      inner_sum, real_inner_smul_right, ← Finset.sum_add_distrib, ← mul_add]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i) ((Ψ i).pos2 A B C D h u v)

/-- The finite-alphabet average of isometric compressions. -/
def compressionMixture {ι : Type*} [Fintype ι] (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : ∑ i, w i = 1) (V : ι → K →L[ℝ] H) (hV : ∀ i, (V i).adjoint.comp (V i) = 1) :
    UCP2 H K :=
  UCP2.mixture w hw hs fun i => stinespring_ucp2 (V i) (hV i)

theorem stinespring_ucp2_apply (V : K →L[ℝ] H) (hV : V.adjoint.comp V = 1)
    (T : H →L[ℝ] H) :
    stinespring_ucp2 V hV T = V.adjoint.comp (T.comp V) := rfl

theorem compressionMixture_apply {ι : Type*} [Fintype ι] (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : ∑ i, w i = 1) (V : ι → K →L[ℝ] H) (hV : ∀ i, (V i).adjoint.comp (V i) = 1)
    (T : H →L[ℝ] H) :
    compressionMixture w hw hs V hV T = ∑ i, w i • (V i).adjoint.comp (T.comp (V i)) := by
  simp only [compressionMixture, UCP2.mixture, LinearMap.sum_apply, LinearMap.smul_apply,
    stinespring_ucp2_apply]

/-- Powers of a positive operator, by conjugating the power two steps back. -/
theorem positive_power {B : H →L[ℝ] H} (hB : B.IsPositive) (n : ℕ) :
    (B ^ n).IsPositive := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp [hB]
  | more n ih _ =>
    have h : (star B * B ^ n * B).IsPositive := ih.adjoint_conj B
    rw [hB.isSelfAdjoint.star_eq, ← pow_succ', ← pow_succ] at h
    exact h

/-- Scalar Jensen on the algebra generated by B. Positivity of
$(B-r)B^j(B-r)$ propagates the inequality $r m_j ≤ m_{j+1}$ for $r=m_1$. -/
theorem moment_jensen (ρ : (H →L[ℝ] H) →ₗ[ℝ] ℝ) (hu : ρ 1 = 1)
    (hp : ∀ A, A.IsPositive → 0 ≤ ρ A) {B : H →L[ℝ] H} (hB : B.IsPositive) (k : ℕ) :
    ρ B ^ k ≤ ρ (B ^ k) := by
  have hr := hp B hB
  have step (j : ℕ) : ρ B * ρ (B ^ j) ≤ ρ (B ^ (j + 1)) := by
    induction j with
    | zero => simp [hu]
    | succ j ih =>
      let D := B - ρ B • (1 : H →L[ℝ] H)
      have hd : (star D * B ^ j * D).IsPositive := (positive_power hB j).adjoint_conj D
      have h := hp _ hd
      have hs : IsSelfAdjoint D :=
        hB.isSelfAdjoint.sub ((IsSelfAdjoint.all (ρ B)).smul (IsSelfAdjoint.one _))
      rw [hs.star_eq] at h
      simp only [D, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
        ← pow_succ', ← pow_succ, map_sub, map_smul, smul_eq_mul] at h
      linarith only [h, mul_le_mul_of_nonneg_left ih hr]
  induction k with
  | zero => simp [hu]
  | succ k ih =>
    rw [pow_succ']
    exact (mul_le_mul_of_nonneg_left ih hr).trans (step k)

section Frame

open Matrix
variable {m n : ℕ}

/-- Coordinates in the standard orthonormal basis. -/
abbrev coords (n : ℕ) := (toEuclideanCLM (𝕜 := ℝ) (n := Fin n)).symm

theorem coords_star (T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    coords n (star T) = star (coords n T) := (coords n).map_star' T

theorem coords_positive (T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    (coords n T).PosSemidef ↔ T.IsPositive := by
  rw [← Matrix.isPositive_toEuclideanLin_iff, ← coe_toEuclideanCLM_eq_toEuclideanLin,
    coords, StarAlgEquiv.apply_symm_apply, isPositive_toLinearMap_iff]

variable (Ψ : UCP2 H (EuclideanSpace ℝ (Fin n)))

/-- Matrix output of a two-positive map. -/
def UCP2.matrix : (H →L[ℝ] H) →ₗ[ℝ] Frame.Mat n where
  toFun T := coords n (Ψ T)
  map_add' := by intros; simp
  map_smul' := by intros; simp

theorem UCP2.matrix_positive {T : H →L[ℝ] H} (h : T.IsPositive) :
    (Ψ.matrix T).PosSemidef :=
  (coords_positive _).mpr (Ψ.map_positive h)

theorem UCP2.matrix_square {T : H →L[ℝ] H} (h : IsSelfAdjoint T) :
    (Ψ.matrix (T ^ 2) - Ψ.matrix T ^ 2).PosSemidef := by
  simpa only [map_sub, map_pow] using! (coords_positive _).mpr (Ψ.schwarz_square h)

/-- The four map hypotheses used in `Frame.state_norm_limsup_le`. -/
theorem frame_map (Λ : UCP2 (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin n)))
    (Y : Frame.Mat m) :
    let φ := Λ.matrix.comp (toEuclideanCLM.toAlgEquiv.toLinearMap)
    φ 1 = 1 ∧ φ Yᵀ = (φ Y)ᵀ ∧
      (∀ A, A.PosSemidef → (φ A).PosSemidef) ∧
      (∀ A, A.IsHermitian → (φ (A ^ 2) - (φ A) ^ 2).PosSemidef) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change coords n (Λ ((coords m).symm 1)) = 1
    rw [map_one, Λ.unital, map_one]
  · change coords n (Λ ((coords m).symm Yᵀ)) = (coords n (Λ ((coords m).symm Y)))ᵀ
    rw [← conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose,
      map_star, Λ.map_star, coords_star, Matrix.star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial]
  · intro A hA
    apply Λ.matrix_positive
    exact (coords_positive ((coords m).symm A)).mp (by simpa [coords] using hA)
  · intro A hA
    change (Λ.matrix ((coords m).symm (A ^ 2)) - Λ.matrix ((coords m).symm A) ^ 2).PosSemidef
    rw [map_pow]
    exact Λ.matrix_square ((isHermitian_iff_isSelfAdjoint.mp hA).map _)

variable {F : Frame.Mat n}

/-- The normalized trace paired with the frame after applying the map. -/
def frameState (W : Frame.Mat n) : (H →L[ℝ] H) →ₗ[ℝ] ℝ where
  toFun Y := Frame.τ (W * Ψ.matrix Y)
  map_add' X Y := by simp [Frame.τ, Matrix.mul_add, add_div]
  map_smul' r X := by simp [Frame.τ, mul_div_assoc]

open scoped MatrixOrder in
theorem frameState_positive (hF : F.PosSemidef) (A : H →L[ℝ] H) (hA : A.IsPositive) :
    0 ≤ frameState Ψ F A := by
  change 0 ≤ (F * Ψ.matrix A).trace / n
  obtain ⟨C, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hF.nonneg
  rw [Matrix.star_eq_conjTranspose, Matrix.trace_mul_cycle, Matrix.trace_mul_cycle]
  exact div_nonneg ((Ψ.matrix_positive hA).mul_mul_conjTranspose_same C).trace_nonneg
    (by positivity)

theorem frameState_one (hτ : Frame.τ F = 1) : frameState Ψ F 1 = 1 := by
  change Frame.τ (F * coords n (Ψ 1)) = 1
  rw [Ψ.unital, map_one, Matrix.mul_one, hτ]

theorem frameState_star (hF : F.PosSemidef) (Y : H →L[ℝ] H) :
    frameState Ψ F (star Y) = frameState Ψ F Y := by
  change (F * coords n (Ψ (star Y))).trace / n = (F * coords n (Ψ Y)).trace / n
  rw [Ψ.map_star, coords_star, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
    ← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose,
    (isHermitian_iff_isSymm.mp hF.isHermitian).eq, Matrix.trace_mul_comm]

theorem frameState_schwarz (hF : F.PosSemidef) (hτ : Frame.τ F = 1) (Y : H →L[ℝ] H) :
    |frameState Ψ F Y| ^ 2 ≤ frameState Ψ F (Y.adjoint * Y) := by
  let D := Y - frameState Ψ F Y • (1 : H →L[ℝ] H)
  have h := frameState_positive Ψ hF (star D * D) (isPositive_adjoint_comp_self D)
  simp only [D, star_sub, star_smul, star_trivial, star_one, sub_mul, mul_sub,
    smul_mul_assoc, mul_smul_comm, one_mul, mul_one, map_sub, map_smul, smul_eq_mul,
    frameState_one Ψ hτ, frameState_star Ψ hF] at h
  rw [sq_abs, ← star_eq_adjoint]
  linarith only [h]

theorem frameState_trace_bound (hF : F.PosSemidef)
    {A : H →L[ℝ] H} (hA : A.IsPositive) :
    frameState Ψ F A ≤ Real.sqrt (Frame.τ (F ^ 2) * Frame.τ (Ψ.matrix A ^ 2)) := by
  apply Real.le_sqrt_of_sq_le
  change ((F * Ψ.matrix A).trace / n) ^ 2 ≤ _
  unfold Frame.τ
  rw [div_pow, div_mul_div_comm, ← sq]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [sq F, sq (Ψ.matrix A)]
  exact Spectral.trace_mul_sq_le (isHermitian_iff_isSymm.mp hF.isHermitian)
    (isHermitian_iff_isSymm.mp (Ψ.matrix_positive hA).isHermitian)

/-- The four successive inequalities in the frame estimate, including both
intermediate trace moments. The case of exponent zero is allowed. -/
theorem ucp_frame_moment_steps (hF : F.PosSemidef) (hτ : Frame.τ F = 1)
    (Y : H →L[ℝ] H) (k : ℕ) :
    let B := Y.adjoint * Y
    let ρ := frameState Ψ F
    let c := Frame.τ (F ^ 2)
    |ρ Y| ^ (2 * k) ≤ ρ B ^ k ∧
    ρ B ^ k ≤ ρ (B ^ k) ∧
    ρ (B ^ k) ≤ Real.sqrt (c * Frame.τ (Ψ.matrix (B ^ k) ^ 2)) ∧
    Real.sqrt (c * Frame.τ (Ψ.matrix (B ^ k) ^ 2)) ≤
      Real.sqrt (c * Frame.τ (Ψ.matrix (B ^ (2 * k)))) := by
  let B := Y.adjoint * Y
  have hb : B.IsPositive := isPositive_adjoint_comp_self Y
  have hk := positive_power hb k
  refine ⟨?_, moment_jensen _ (frameState_one Ψ hτ) (frameState_positive Ψ hF) hb k,
    frameState_trace_bound Ψ hF hk, ?_⟩
  · rw [pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg _) (frameState_schwarz Ψ hF hτ Y) k
  · apply Real.sqrt_le_sqrt
    apply mul_le_mul_of_nonneg_left _ (div_nonneg (hF.pow 2).trace_nonneg (by positivity))
    have h := (Ψ.matrix_square hk.isSelfAdjoint).trace_nonneg
    rw [trace_sub, sub_nonneg] at h
    rw [Nat.mul_comm 2 k, pow_mul]
    exact div_le_div_of_nonneg_right h (by positivity)

/-- UCP moment bound with the normalized matrix trace of `Tree.Frame`. -/
theorem ucp_frame_moment_chain (hF : F.PosSemidef) (hτ : Frame.τ F = 1)
    (Y : H →L[ℝ] H) (k : ℕ) :
    |Frame.τ (F * Ψ.matrix Y)| ^ (2 * k) ≤
      Real.sqrt (Frame.τ (F ^ 2) * Frame.τ (Ψ.matrix ((Y.adjoint * Y) ^ (2 * k)))) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := ucp_frame_moment_steps Ψ hF hτ Y k
  exact h₁.trans (h₂.trans (h₃.trans h₄))

end Frame

/-! ## The action on a single pointed factor -/

open Paley.Tree.Realization

/-- Real square summable families with the distinguished coordinate basis. -/
abbrev BasisH (I : Type) := Blocks I ℝ

/-- Coordinate vector at a distinguished point. -/
def point {I : Type} (i : I) : BasisH I := Fock.standardBasis I i

theorem point_single {I : Type} [DecidableEq I] (i : I) :
    point i = lp.single 2 i 1 :=
  (Fock.standardBasis I).repr_self i

theorem point_unit {I : Type} (i : I) : ⟪point i, point i⟫ = 1 :=
  Fock.basis_unit _ _

theorem point_coord {I : Type} (i : I) (x : BasisH I) : ⟪point i, x⟫ = x i :=
  Fock.standard_coord i x

namespace Head

variable {W J I E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  (e : W ≃ J × I) (b : HilbertBasis I ℝ E)

/-- Group the word coordinates by their tail, in the chosen basis of the factor. -/
def split : BasisH W ≃ₗᵢ[ℝ] Blocks J E :=
  ((Fock.standardBasis W).reindex e).repr.trans (blockBasis J b).repr.symm

theorem coord (x : BasisH W) (w : W) :
    ⟪b (e w).2, split e b x (e w).1⟫ = x w := by
  rw [← blockBasis_coord b (split e b x) (e w)]
  change (blockBasis J b).repr ((blockBasis J b).repr.symm
    (((Fock.standardBasis W).reindex e).repr x)) (e w) = _
  rw [LinearIsometryEquiv.apply_symm_apply, HilbertBasis.repr_reindex_apply,
    Equiv.symm_apply_apply]
  rfl

/-- The factor acts on every copy indexed by a tail. -/
def rep : (E →L[ℝ] E) →ₐ[ℝ] (BasisH W →L[ℝ] BasisH W) :=
  (transport (split e b)).comp (amplify J)

theorem act (a : E →L[ℝ] E) (x : BasisH W) (t : J) :
    split e b (rep e b a x) t = a (split e b x t) := by
  rw [rep, AlgHom.comp_apply, transport_apply, amplify_apply]

theorem adjoint_rep (a : E →L[ℝ] E) :
    (rep e b a).adjoint = rep e b a.adjoint := by
  refine ContinuousLinearMap.ext fun x => ext_inner_right ℝ fun y => ?_
  rw [adjoint_inner_left, ← (split e b).inner_map_map x,
    ← (split e b).inner_map_map (rep e b a.adjoint x), lp.inner_eq_tsum, lp.inner_eq_tsum]
  exact tsum_congr fun t => by rw [act, act, adjoint_inner_left]

theorem symm {a : E →L[ℝ] E} (ha : SymOp a) : SymOp (rep e b a) :=
  transport_symm (amplify_symm ha _) _

theorem positive {a : E →L[ℝ] E} (ha : PosOp a) : PosOp (rep e b a) :=
  transport_pos (amplify_pos ha _) _

open scoped Classical in
/-- Include one copy of the factor in the product. -/
def embed (t : J) : E →ₗᵢ[ℝ] BasisH W where
  toLinearMap := (split e b).symm.toLinearEquiv.toLinearMap.comp
    (lp.singleContinuousLinearMap ℝ (fun _ : J => E) 2 t).toLinearMap
  norm_map' x := by
    change ‖(split e b).symm (lp.single 2 t x)‖ = _
    rw [LinearIsometryEquiv.norm_map, lp.norm_single (by norm_num)]

open scoped Classical in
theorem split_embed (t : J) (x : E) : split e b (embed e b t x) = lp.single 2 t x :=
  (split e b).apply_symm_apply _

theorem embed_point (w : W) :
    embed e b (e w).1 (b (e w).2) = point w := by
  classical
  refine ext_inner_right ℝ fun x => ?_
  rw [point_coord, ← (split e b).inner_map_map, split_embed, lp.inner_single_left, coord]

theorem intertwine (t : J) (a : E →L[ℝ] E) (x : E) :
    rep e b a (embed e b t x) = embed e b t (a x) := by
  classical
  refine (split e b).injective (lp.ext (funext fun j => ?_))
  rw [act, split_embed, split_embed]
  by_cases h : j = t
  · subst j
    simp
  · rw [lp.single_apply_ne _ _ _ h, lp.single_apply_ne _ _ _ h, map_zero]

theorem norm_rep (t : J) (a : E →L[ℝ] E) : ‖rep e b a‖ = ‖a‖ := by
  apply le_antisymm
  · refine opNorm_le_bound _ (norm_nonneg _) fun x => ?_
    rw [← (split e b).norm_map (rep e b a x), rep, AlgHom.comp_apply, transport_apply]
    refine (lp.norm_mono (y := ‖a‖ • split e b x) (by norm_num)
      (block_le a (split e b x))).trans_eq ?_
    rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _), LinearIsometryEquiv.norm_map]
  · refine opNorm_le_bound _ (norm_nonneg _) fun x => ?_
    simpa only [intertwine, LinearIsometry.norm_map] using
      (rep e b a).le_opNorm (embed e b t x)

theorem expectation (w : W) (a : E →L[ℝ] E) :
    ⟪point w, rep e b a (point w)⟫ = ⟪b (e w).2, a (b (e w).2)⟫ := by
  rw [← embed_point e b w, intertwine, LinearIsometry.inner_map_map]

/-- Projection onto the copies of the distinguished vector. -/
def proj (o : I) := rep e b (vacuum (b o))

theorem ortho (o : I) : OrthoProj (proj e b o) :=
  transport_proj (amplify_proj (vacuum_proj (Fock.basis_unit b o)) _) _

theorem compression (o : I) (a : E →L[ℝ] E) :
    proj e b o * rep e b a * proj e b o = ⟪b o, a (b o)⟫ • proj e b o := by
  unfold proj
  rw [← map_mul, ← map_mul, ← map_smul]
  congr 1
  refine ContinuousLinearMap.ext fun x => ?_
  simp only [mul_apply_eq_comp, vacuum_apply, map_smul, smul_apply,
    smul_smul, mul_comm]

theorem proj_coord (o : I) (x : BasisH W) (w : W) [DecidableEq I] :
    proj e b o x w = if (e w).2 = o then x w else 0 := by
  rw [← coord e b (proj e b o x) w, proj, act, vacuum_apply, real_inner_smul_right,
    orthonormal_iff_ite.mp b.orthonormal]
  split
  · next h => rw [mul_one, ← h, coord]
  · rw [mul_zero]

end Head

/-! ## Alternating words and the two decompositions -/

variable {I₁ I₂ : Type} (o₁ : I₁) (o₂ : I₂)

mutual
  /-- A possible tail after a letter from the second factor. -/
  inductive Tail₁ (o₁ : I₁) (o₂ : I₂) where
    | nil
    | cons (i : {i : I₁ // i ≠ o₁}) (t : Tail₂ o₁ o₂)

  /-- A possible tail after a letter from the first factor. -/
  inductive Tail₂ (o₁ : I₁) (o₂ : I₂) where
    | nil
    | cons (i : {i : I₂ // i ≠ o₂}) (t : Tail₁ o₁ o₂)
end

/-- The vacuum and all nonempty reduced words. -/
inductive AltWord (I₁ : Type) (o₁ : I₁) (I₂ : Type) (o₂ : I₂) where
  | nil
  | cons₁ (i : {i : I₁ // i ≠ o₁}) (t : Tail₂ o₁ o₂)
  | cons₂ (i : {i : I₂ // i ≠ o₂}) (t : Tail₁ o₁ o₂)

/-- The reduced product Hilbert space, including the empty word. -/
abbrev FreeProdH := BasisH (AltWord I₁ o₁ I₂ o₂)

/-- The shared vacuum. -/
def Ω : FreeProdH o₁ o₂ := point AltWord.nil

theorem omega_unit : ⟪Ω o₁ o₂, Ω o₁ o₂⟫ = 1 := point_unit _

open scoped Classical in
/-- Strip the first letter if it belongs to factor one. Otherwise record
the vacuum index and keep the word as the tail. -/
def read₁ : AltWord I₁ o₁ I₂ o₂ ≃ Tail₂ o₁ o₂ × I₁ where
  toFun
    | .nil => (.nil, o₁)
    | .cons₁ i t => (t, i.val)
    | .cons₂ j t => (.cons j t, o₁)
  invFun p :=
    if h : p.2 = o₁ then
      match p.1 with
      | .nil => .nil
      | .cons j t => .cons₂ j t
    else .cons₁ ⟨p.2, h⟩ p.1
  left_inv := by
    rintro (_ | ⟨⟨i, hi⟩, t⟩ | ⟨j, t⟩) <;> simp [*]
  right_inv := by
    rintro ⟨t, i⟩
    by_cases h : i = o₁
    · subst i
      cases t <;> simp
    · simp [h]

open scoped Classical in
/-- The same decomposition at factor two. -/
def read₂ : AltWord I₁ o₁ I₂ o₂ ≃ Tail₁ o₁ o₂ × I₂ where
  toFun
    | .nil => (.nil, o₂)
    | .cons₁ i t => (.cons i t, o₂)
    | .cons₂ j t => (t, j.val)
  invFun p :=
    if h : p.2 = o₂ then
      match p.1 with
      | .nil => .nil
      | .cons i t => .cons₁ i t
    else .cons₂ ⟨p.2, h⟩ p.1
  left_inv := by
    rintro (_ | ⟨i, t⟩ | ⟨⟨j, hj⟩, t⟩) <;> simp [*]
  right_inv := by
    rintro ⟨t, j⟩
    by_cases h : j = o₂
    · subst j
      cases t <;> simp
    · simp [h]

/-- The copy of the first factor over the empty tail. -/
def embed₁ : BasisH I₁ →ₗᵢ[ℝ] FreeProdH o₁ o₂ :=
  Head.embed (read₁ o₁ o₂) (Fock.standardBasis I₁) .nil

/-- The copy of the second factor over the empty tail. -/
def embed₂ : BasisH I₂ →ₗᵢ[ℝ] FreeProdH o₁ o₂ :=
  Head.embed (read₂ o₁ o₂) (Fock.standardBasis I₂) .nil

theorem embed₁_point : embed₁ o₁ o₂ (point o₁) = Ω o₁ o₂ :=
  Head.embed_point (read₁ o₁ o₂) (Fock.standardBasis I₁) .nil

theorem embed₂_point : embed₂ o₁ o₂ (point o₂) = Ω o₁ o₂ :=
  Head.embed_point (read₂ o₁ o₂) (Fock.standardBasis I₂) .nil

/-- Left representation of the first full operator algebra. -/
def rep₁ := Head.rep (read₁ o₁ o₂) (Fock.standardBasis I₁)

/-- Left representation of the second full operator algebra. -/
def rep₂ := Head.rep (read₂ o₁ o₂) (Fock.standardBasis I₂)

/-- The empty word and words beginning in the second factor. -/
def P₁ := Head.proj (read₁ o₁ o₂) (Fock.standardBasis I₁) o₁

/-- The empty word and words beginning in the first factor. -/
def P₂ := Head.proj (read₂ o₁ o₂) (Fock.standardBasis I₂) o₂

theorem ortho₁ : OrthoProj (P₁ o₁ o₂) := Head.ortho _ _ _

theorem ortho₂ : OrthoProj (P₂ o₁ o₂) := Head.ortho _ _ _

theorem P₁_apply (x : FreeProdH o₁ o₂) (w : AltWord I₁ o₁ I₂ o₂) :
    P₁ o₁ o₂ x w = match w with
      | .cons₁ _ _ => 0
      | _ => x w := by
  classical
  rw [P₁, Head.proj_coord]
  cases w with
  | cons₁ i t => simp [read₁, i.property]
  | _ => simp [read₁]

theorem P₂_apply (x : FreeProdH o₁ o₂) (w : AltWord I₁ o₁ I₂ o₂) :
    P₂ o₁ o₂ x w = match w with
      | .cons₂ _ _ => 0
      | _ => x w := by
  classical
  rw [P₂, Head.proj_coord]
  cases w with
  | cons₂ i t => simp [read₂, i.property]
  | _ => simp [read₂]

/-- The only overlap of the two projections is the empty word. -/
theorem projection_sum : P₁ o₁ o₂ + P₂ o₁ o₂ = 1 + vacuum (Ω o₁ o₂) := by
  classical
  refine ContinuousLinearMap.ext fun x => lp.ext (funext fun w => ?_)
  rw [add_apply, add_apply, one_apply_eq_self, vacuum_apply, Ω, point_coord]
  simp only [lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    P₁_apply, P₂_apply, point_single]
  cases w <;> simp

theorem hcover (x : FreeProdH o₁ o₂) :
    ⟪x, (1 - P₂ o₁ o₂) x⟫ ≤ ⟪x, P₁ o₁ o₂ x⟫ := by
  have h := congrArg (fun T : FreeProdH o₁ o₂ →L[ℝ] FreeProdH o₁ o₂ => ⟪x, T x⟫)
    (projection_sum o₁ o₂)
  simp only [add_apply, one_apply_eq_self, inner_add_right, vacuum_apply,
    real_inner_smul_right, real_inner_comm x (Ω o₁ o₂)] at h
  rw [sub_apply, one_apply_eq_self, inner_sub_right]
  linarith only [h, sq_nonneg ⟪x, Ω o₁ o₂⟫]

section FactorLaws

variable (a : BasisH I₁ →L[ℝ] BasisH I₁) (b : BasisH I₂ →L[ℝ] BasisH I₂)

theorem norm_rep₁ : ‖rep₁ o₁ o₂ a‖ = ‖a‖ :=
  Head.norm_rep (read₁ o₁ o₂) _ .nil a

theorem norm_rep₂ : ‖rep₂ o₁ o₂ b‖ = ‖b‖ :=
  Head.norm_rep (read₂ o₁ o₂) _ .nil b

theorem adjoint_rep₁ : (rep₁ o₁ o₂ a).adjoint = rep₁ o₁ o₂ a.adjoint :=
  Head.adjoint_rep _ _ a

theorem adjoint_rep₂ : (rep₂ o₁ o₂ b).adjoint = rep₂ o₁ o₂ b.adjoint :=
  Head.adjoint_rep _ _ b

theorem symm_rep₁ (ha : SymOp a) : SymOp (rep₁ o₁ o₂ a) := Head.symm _ _ ha

theorem symm_rep₂ (hb : SymOp b) : SymOp (rep₂ o₁ o₂ b) := Head.symm _ _ hb

theorem vacuum_rep₁ : ⟪Ω o₁ o₂, rep₁ o₁ o₂ a (Ω o₁ o₂)⟫ = ⟪point o₁, a (point o₁)⟫ :=
  Head.expectation (read₁ o₁ o₂) (Fock.standardBasis I₁) .nil a

theorem vacuum_rep₂ : ⟪Ω o₁ o₂, rep₂ o₁ o₂ b (Ω o₁ o₂)⟫ = ⟪point o₂, b (point o₂)⟫ :=
  Head.expectation (read₂ o₁ o₂) (Fock.standardBasis I₂) .nil b

theorem compression₁ :
    P₁ o₁ o₂ * rep₁ o₁ o₂ a * P₁ o₁ o₂ = ⟪point o₁, a (point o₁)⟫ • P₁ o₁ o₂ :=
  Head.compression _ _ _ _

theorem compression₂ :
    P₂ o₁ o₂ * rep₂ o₁ o₂ b * P₂ o₁ o₂ = ⟪point o₂, b (point o₂)⟫ • P₂ o₁ o₂ :=
  Head.compression _ _ _ _

end FactorLaws

/-- Restrict a full factor to an algebra of continuous functions. This gives
the scalar compression interface used by the tree projection estimates. -/
theorem Head.scalarCompression {W J I E : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (e : W ≃ J × I) (b : HilbertBasis I ℝ E) (o : I)
    (Z : VertexAlgebra →ₐ[ℝ] (E →L[ℝ] E)) (τ : (ℝ → ℝ) → ℝ)
    (hs : ∀ f, SymOp (Z f)) (hp : ∀ f, (∀ z, 0 ≤ f z) → PosOp (Z f))
    (ht : ∀ f hf, ⟪b o, Z (vertexFn f hf) (b o)⟫ = τ f) :
    ScalarCompression ((Head.rep e b).comp Z) (Head.proj e b o) τ := by
  refine ⟨fun f => Head.symm _ _ (hs f), fun f h => Head.positive _ _ (hp f h),
    fun f hf x => ?_⟩
  have h := congrArg (fun A : BasisH W →L[ℝ] BasisH W => A x)
    (Head.compression e b o (Z (vertexFn f hf)))
  simp only [mul_apply_eq_comp, smul_apply, ht] at h
  have p := Head.ortho e b o
  rw [AlgHom.comp_apply, ← p.idem x, p.symm, p.idem, h, real_inner_smul_right]

/-! ## Free independence -/

section Alternation

variable {A G : Type} [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- A centered leftmost letter takes the product of the remaining letters
from the range of its projection to the kernel. -/
private theorem alternating_kernel (v : G) (L P : A → G →L[ℝ] G) (r : A → ℝ)
    (R : A → A → Prop) (unit : ∀ a, P a v = v)
    (switch : ∀ a b, R a b → ∀ x, P b x = 0 → P a x = x)
    (compress : ∀ a, P a * L a * P a = r a • P a)
    (a : A) (l : List A) (halt : (a :: l).IsChain R)
    (hc : ∀ b ∈ a :: l, r b = 0) :
    P a (((a :: l).map L).prod v) = 0 := by
  have step (d : A) (hd : r d = 0) (x : G) (hx : P d x = x) : P d (L d x) = 0 := by
    have h := congrArg (fun T : G →L[ℝ] G => T x) (compress d)
    simpa only [mul_apply_eq_comp, hx, hd, zero_smul, zero_apply] using h
  induction l generalizing a with
  | nil =>
    rw [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_apply_eq_comp,
      one_apply_eq_self]
    exact step a (hc a (List.mem_cons_self ..)) v (unit a)
  | cons b l ih =>
    obtain ⟨hab, ht⟩ := List.isChain_cons_cons.mp halt
    rw [List.map_cons, List.prod_cons, mul_apply_eq_comp]
    apply step a (hc a (List.mem_cons_self ..))
    exact switch a b hab _ (ih b ht fun c h => hc c (List.mem_cons_of_mem _ h))

end Alternation

theorem P₁_vacuum : P₁ o₁ o₂ (Ω o₁ o₂) = Ω o₁ o₂ := by
  classical
  refine lp.ext (funext fun w => ?_)
  rw [P₁_apply]
  cases w <;> simp [Ω, point_single]

theorem P₂_vacuum : P₂ o₁ o₂ (Ω o₁ o₂) = Ω o₁ o₂ := by
  classical
  refine lp.ext (funext fun w => ?_)
  rw [P₂_apply]
  cases w <;> simp [Ω, point_single]

theorem P₁_of_ker₂ (x : FreeProdH o₁ o₂) (h : P₂ o₁ o₂ x = 0) : P₁ o₁ o₂ x = x := by
  refine lp.ext (funext fun w => ?_)
  have hw := P₂_apply o₁ o₂ x w
  rw [h, lp.coeFn_zero, Pi.zero_apply] at hw
  rw [P₁_apply]
  cases w <;> first | rfl | exact hw

theorem P₂_of_ker₁ (x : FreeProdH o₁ o₂) (h : P₁ o₁ o₂ x = 0) : P₂ o₁ o₂ x = x := by
  refine lp.ext (funext fun w => ?_)
  have hw := P₁_apply o₁ o₂ x w
  rw [h, lp.coeFn_zero, Pi.zero_apply] at hw
  rw [P₂_apply]
  cases w <;> first | rfl | exact hw

section ArbitraryBasis

variable {E D : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]

/-- The word projection is independent of the choice of orthonormal coordinates. -/
theorem Head.proj_standard {W J I : Type} (e : W ≃ J × I) (b : HilbertBasis I ℝ E)
    (o : I) : Head.proj e b o = Head.proj e (Fock.standardBasis I) o := by
  classical
  refine ContinuousLinearMap.ext fun x => lp.ext (funext fun w => ?_)
  rw [Head.proj_coord, Head.proj_coord]

/-- A letter remembers which full operator algebra it comes from. -/
abbrev Letter (E D : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup D] [NormedSpace ℝ D] :=
  (E →L[ℝ] E) ⊕ (D →L[ℝ] D)

/-- Expectation in the letter's own pointed space. -/
def letterMean (u : E) (v : D) : Letter E D → ℝ :=
  Sum.elim (fun a => ⟪u, a u⟫) (fun b => ⟪v, b v⟫)

/-- Voiculescu's vanishing theorem in arbitrary Hilbert bases. The distinguished
basis indices specify the unit vectors. Such bases exist by `Fock.pointed_basis`. -/
theorem free_product_independent_basis (b : HilbertBasis I₁ ℝ E) (c : HilbertBasis I₂ ℝ D)
    (l : List (Letter E D)) (hne : l ≠ [])
    (halt : l.IsChain (fun a d => a.isLeft ≠ d.isLeft))
    (hc : ∀ a ∈ l, letterMean (b o₁) (c o₂) a = 0) :
    let L := Sum.elim (Head.rep (read₁ o₁ o₂) b) (Head.rep (read₂ o₁ o₂) c)
    ⟪Ω o₁ o₂, (l.map L).prod (Ω o₁ o₂)⟫ = 0 := by
  intro L
  let P : Letter E D → FreeProdH o₁ o₂ →L[ℝ] FreeProdH o₁ o₂ :=
    Sum.elim (fun _ => P₁ o₁ o₂) (fun _ => P₂ o₁ o₂)
  have unit (a) : P a (Ω o₁ o₂) = Ω o₁ o₂ := by
    cases a
    · exact P₁_vacuum o₁ o₂
    · exact P₂_vacuum o₁ o₂
  have switch (a d : Letter E D) (h : a.isLeft ≠ d.isLeft) :
      ∀ x, P d x = 0 → P a x = x := by
    cases a <;> cases d
    · exact (h rfl).elim
    · exact P₁_of_ker₂ o₁ o₂
    · exact P₂_of_ker₁ o₁ o₂
    · exact (h rfl).elim
  have comp (a) : P a * L a * P a = letterMean (b o₁) (c o₂) a • P a := by
    cases a with
    | inl a =>
      have h := Head.compression (read₁ o₁ o₂) b o₁ a
      rw [Head.proj_standard] at h
      exact h
    | inr a =>
      have h := Head.compression (read₂ o₁ o₂) c o₂ a
      rw [Head.proj_standard] at h
      exact h
  cases l with
  | nil => exact (hne rfl).elim
  | cons a l =>
    have h := alternating_kernel (Ω o₁ o₂) L P _ _ unit switch comp a l halt hc
    have hs : SymOp (P a) := by
      cases a
      · exact (ortho₁ o₁ o₂).symm
      · exact (ortho₂ o₁ o₂).symm
    rw [← unit a, hs, unit, h, inner_zero_right]

/-- For any two pointed real Hilbert spaces, a single choice of bases gives
the free representations simultaneously for every alternating product. -/
theorem pointed_free_product (u : E) (v : D) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ∃ (s : Set E) (t : Set D) (b : HilbertBasis s ℝ E) (c : HilbertBasis t ℝ D)
      (i : s) (j : t), b i = u ∧ c j = v ∧
      ∀ l : List (Letter E D), l ≠ [] → l.IsChain (fun a d => a.isLeft ≠ d.isLeft) →
        (∀ a ∈ l, letterMean u v a = 0) →
        let L := Sum.elim (Head.rep (read₁ i j) b) (Head.rep (read₂ i j) c)
        ⟪Ω i j, (l.map L).prod (Ω i j)⟫ = 0 := by
  obtain ⟨s, b, i, hi⟩ := Fock.pointed_basis u hu
  obtain ⟨t, c, j, hj⟩ := Fock.pointed_basis v hv
  refine ⟨s, t, b, c, i, j, hi, hj, fun l hne halt hc => ?_⟩
  apply free_product_independent_basis i j b c l hne halt
  rw [hi, hj]
  exact hc

end ArbitraryBasis

/-- Every nonempty alternating product of centered letters from the two
full operator algebras has zero expectation in the shared vacuum. -/
theorem free_product_independent (l : List (Letter (BasisH I₁) (BasisH I₂))) (hne : l ≠ [])
    (halt : l.IsChain (fun a b => a.isLeft ≠ b.isLeft))
    (hc : ∀ a ∈ l, letterMean (point o₁) (point o₂) a = 0) :
    ⟪Ω o₁ o₂, (l.map (Sum.elim (rep₁ o₁ o₂) (rep₂ o₁ o₂))).prod (Ω o₁ o₂)⟫ = 0 :=
  free_product_independent_basis o₁ o₂ (Fock.standardBasis I₁) (Fock.standardBasis I₂)
    l hne halt hc

end Paley.FreeProb
