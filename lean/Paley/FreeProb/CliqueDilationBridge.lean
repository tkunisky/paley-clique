/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.FreeProb.CubicFiberLawBridge
public import Paley.Tree.OuterFiberGramCert
import Mathlib.Tactic

/-!
# End-to-end free-probability dilation bridge

This module connects the concrete cubic-fiber Markov dilation stages of
`Paley.FreeProb.CubicFiberDilation` and `Paley.FreeProb.CubicFiberLawBridge` to:

* the concrete Boca free-product dilation (`Boca.polynomial_kraus`, `Boca.exists_tower`,
 `Boca.boca`) and its shifted matrix trace-Jensen and frame-moment inequalities
 (`trace_jensen_shift`, `trace_jensen_matrix`, `ucp_frame_moment_chain`),
* the concrete reduced free product `Realization.H uniform01` of `C_2^{*4}` with
 `L^∞(uniform01)` carrying the quantile-coupled `Degree8.dilationLaw` multiplier, and
* the unconditional degree-eight Gram-matrix edge bound
 (`Realization.product_hinner_unconditional`, `Realization.model_edges_unconditional`)
 and Row 7 (`0.66605`) forcing margin (`Degree8.dilation_forcing_margin`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.FreeProb.CliqueDilationBridge

open Paley.FreeProb Paley.Tree ContinuousLinearMap Filter Topology MeasureTheory
open scoped RealInnerProductSpace

/-! ## Concrete cubic-stage coordinates and spectral calculus -/

section StageSpectral

open Polynomial

/-- Rescaled knot coordinates for cubic stage `m`, divided by `Degree8.scale`. -/
def stageCoord (m : ℕ) : Knot m → ℝ :=
  fun i => (CubicFiber.stage m).grid.knots i / Degree8.scale

/-- Unscaled stage-`m` coordinate polynomial `∑ i, s_i p_{m,i}(X)`. -/
def stageCoordPoly (m : ℕ) : ℝ[X] :=
  ∑ i : Knot m, (CubicFiber.stage m).grid.knots i • stagePoly m i

theorem stageCoordPoly_eval (m : ℕ) (t : Barycentric.Domain 2) :
    (stageCoordPoly m).eval t.val = (CubicFiber.stage m).coord t := by
  unfold stageCoordPoly CubicStage.coord CubicStage.apply
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.eval_smul, smul_eq_mul]
  rfl

theorem stage_loss_eq (m : ℕ) : (CubicFiber.stage m).loss = 1 / (m + 1 : ℝ) := by
  change ((2 * (m + 2) : ℕ) : ℝ) * ((1 / (m + 1 : ℝ)) / ((2 * (m + 2) : ℕ) : ℝ)) = _
  rw [mul_div_cancel₀ _ (by positivity)]

theorem stageCoordPoly_sub_X_bound (m : ℕ) (t : Barycentric.Domain 2) :
    |(stageCoordPoly m - Polynomial.X).eval t.val| ≤ 6 * (CubicFiber.stage m).loss := by
  rw [Polynomial.eval_sub, stageCoordPoly_eval, Polynomial.eval_X]
  have h := (CubicFiber.stage m).coord_bound t
  linarith

theorem stageCoordPoly_sub_X_bound_nat (m : ℕ) (t : Barycentric.Domain 2) :
    |(stageCoordPoly m - Polynomial.X).eval t.val| ≤ 6 / (m + 1 : ℝ) := by
  have h := stageCoordPoly_sub_X_bound m t
  rw [stage_loss_eq, mul_one_div] at h
  exact h

theorem stageCoordPoly_allowed (m : ℕ) : stageCoordPoly m ∈ allowedCharacters :=
  Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (stagePoly_allowed m i)

private def toLinearMapAlgHom (K : Type*) [NormedAddCommGroup K] [NormedSpace ℝ K] :
    (K →L[ℝ] K) →ₐ[ℝ] (K →ₗ[ℝ] K) where
  toFun := ContinuousLinearMap.toLinearMap
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' r := by
    ext x
    simp [Algebra.algebraMap_eq_smul_one]

/-- The linear-map spectrum of a bounded operator on a complete real Hilbert space
lies inside `[-‖B‖, ‖B‖]`. -/
theorem spectrum_toLinearMap_subset_domain {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℝ K] [CompleteSpace K] {R : ℝ} {B : K →L[ℝ] K} (hB : ‖B‖ ≤ R) :
    spectrum ℝ B.toLinearMap ⊆ Barycentric.Domain R := by
  intro z hz
  have hz' : z ∈ spectrum ℝ B := by
    intro hu
    apply hz
    have hu' := hu.map (toLinearMapAlgHom K)
    rw [map_sub, AlgHom.commutes] at hu'
    exact hu'
  have h := (spectrum.norm_le_norm_of_mem hz').trans hB
  exact abs_le.mp (by rwa [← Real.norm_eq_abs])

/-- Finite-dimensional spectral functional calculus norm bound for a self-adjoint operator. -/
theorem norm_aeval_le_of_selfAdjoint {K : Type} [NormedAddCommGroup K]
    [InnerProductSpace ℝ K] [CompleteSpace K] [FiniteDimensional ℝ K]
    {R : ℝ} {B : K →L[ℝ] K} (hv : IsSelfAdjoint B)
    (hs : spectrum ℝ B.toLinearMap ⊆ Barycentric.Domain R)
    (p : ℝ[X]) {M : ℝ} (hM : 0 ≤ M)
    (hp : ∀ t : Barycentric.Domain R, |p.eval t.val| ≤ M) :
    ‖Polynomial.aeval B p‖ ≤ M := by
  let h := hv.isSymmetric
  let eig := h.eigenvalues rfl
  let U := (h.eigenvectorBasis rfl).repr
  let D := (Realization.transport U).comp (Boca.diagonal ℝ).toAlgHom
  have hd : D eig = B := by
    refine ContinuousLinearMap.ext fun x => U.injective ?_
    change U (Realization.transport U (Boca.diagonal ℝ eig) x) = U (B x)
    rw [Realization.transport_apply]
    ext i
    exact (h.eigenvectorBasis_apply_self_apply rfl x i).symm
  have hae : Polynomial.aeval B p = D (fun j => p.eval (eig j)) := by
    rw [← hd, Polynomial.aeval_algHom_apply]
    apply congrArg D
    ext j
    rw [Polynomial.aeval_pi_apply₂, Polynomial.coe_aeval_eq_eval]
  rw [hae]
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun x => ?_
  rw [← U.norm_map (D _ x), ← U.norm_map x]
  change ‖U (Realization.transport U (Boca.diagonal ℝ (fun j => p.eval (eig j))) x)‖ ≤ _
  rw [Realization.transport_apply]
  apply le_of_sq_le_sq _ (mul_nonneg hM (norm_nonneg _))
  rw [mul_pow, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    PiLp.inner_apply, PiLp.inner_apply, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  change ⟪p.eval (eig j) • U x j, p.eval (eig j) • U x j⟫ ≤ M ^ 2 * ⟪U x j, U x j⟫
  rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← sq]
  have hj := hp ⟨eig j, hs (h.hasEigenvalue_eigenvalues rfl j).mem_spectrum⟩
  have hsq : p.eval (eig j) ^ 2 ≤ M ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hj 2
  exact mul_le_mul_of_nonneg_right hsq real_inner_self_nonneg

end StageSpectral

/-! ## Concrete cubic-stage Boca free-product dilation -/

section StageBoca

open Polynomial

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A]
  {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]

/-- Diagonal Kraus operators at cubic stage `m` for a self-adjoint operator `B` with `‖B‖ ≤ 2`,
constructed from the permitted cubic-fiber polynomials `stagePoly m`. -/
def stageKraus [FiniteDimensional ℝ K] (m : ℕ) {B : K →L[ℝ] K}
    (hv : IsSelfAdjoint B) (hB : ‖B‖ ≤ 2) : Knot m → K →L[ℝ] K :=
  (Boca.polynomial_kraus hv (spectrum_toLinearMap_subset_domain hB)
    (stagePoly m) (stagePoly_nonneg m) (stagePoly_sum m)).choose

theorem stageKraus_effects [FiniteDimensional ℝ K] (m : ℕ) {B : K →L[ℝ] K}
    (hv : IsSelfAdjoint B) (hB : ‖B‖ ≤ 2) (i : Knot m) :
    Boca.effects (stageKraus m hv hB) i = Polynomial.aeval B (stagePoly m i) :=
  (Boca.polynomial_kraus hv (spectrum_toLinearMap_subset_domain hB)
    (stagePoly m) (stagePoly_nonneg m) (stagePoly_sum m)).choose_spec.1 i

theorem stageKraus_sum [FiniteDimensional ℝ K] (m : ℕ) {B : K →L[ℝ] K}
    (hv : IsSelfAdjoint B) (hB : ‖B‖ ≤ 2) :
    ∑ i : Knot m, Boca.effects (stageKraus m hv hB) i = 1 :=
  (Boca.polynomial_kraus hv (spectrum_toLinearMap_subset_domain hB)
    (stagePoly m) (stagePoly_nonneg m) (stagePoly_sum m)).choose_spec.2

def stageTowerS (m : ℕ) (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    [CompleteSpace K] (ρ : A →⋆ₐ[ℝ] (D →L[ℝ] D)) (v : D) (hv : ‖v‖ = 1) :
    Set (Boca.Alphabet (2 * (m + 2))) :=
  (Boca.exists_tower K (stageMass_pos m) (stageMass_sum m) v hv ρ).choose

def stageTowerT (m : ℕ) (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    [CompleteSpace K] (ρ : A →⋆ₐ[ℝ] (D →L[ℝ] D)) (v : D) (hv : ‖v‖ = 1) : Set D :=
  (Boca.exists_tower K (stageMass_pos m) (stageMass_sum m) v hv ρ).choose_spec.choose

def stageTowerL (m : ℕ) (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    [CompleteSpace K] (ρ : A →⋆ₐ[ℝ] (D →L[ℝ] D)) (v : D) (hv : ‖v‖ = 1) :
    Set (Boca.Column (2 * (m + 2)) K) :=
  (Boca.exists_tower K (stageMass_pos m) (stageMass_sum m) v hv ρ).choose_spec.choose_spec.choose

def stageTowerI (m : ℕ) (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    [CompleteSpace K] (ρ : A →⋆ₐ[ℝ] (D →L[ℝ] D)) (v : D) (hv : ‖v‖ = 1) :
    stageTowerS m K ρ v hv :=
  (Boca.exists_tower K (stageMass_pos m) (stageMass_sum m) v hv
    ρ).choose_spec.choose_spec.choose_spec.choose

def stageTowerJ (m : ℕ) (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    [CompleteSpace K] (ρ : A →⋆ₐ[ℝ] (D →L[ℝ] D)) (v : D) (hv : ‖v‖ = 1) :
    stageTowerT m K ρ v hv :=
  (Boca.exists_tower K (stageMass_pos m) (stageMass_sum m) v hv
    ρ).choose_spec.choose_spec.choose_spec.choose_spec.choose

abbrev stageBocaFiber (m : ℕ) (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    [CompleteSpace K] (ρ : A →⋆ₐ[ℝ] (D →L[ℝ] D)) (v : D) (hv : ‖v‖ = 1) : Type :=
  Realization.Blocks (stageTowerL m K ρ v hv)
    (FreeProdH (stageTowerI m K ρ v hv) (stageTowerJ m K ρ v hv))

def stageTower (m : ℕ) (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    [CompleteSpace K] (ρ : A →⋆ₐ[ℝ] (D →L[ℝ] D)) (v : D) (hv : ‖v‖ = 1) :
    Boca.Tower K (stageBocaFiber m K ρ v hv) (stageMass m) (fun a => ⟪v, ρ a v⟫) :=
  Classical.choice (Boca.exists_tower K (stageMass_pos m) (stageMass_sum m) v hv
    ρ).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec

/-- The concrete dilated Hilbert space for cubic stage `m`. -/
abbrev stageBocaH (m : ℕ) (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    [CompleteSpace K] (ρ : A →⋆ₐ[ℝ] (D →L[ℝ] D)) (v : D) (hv : ‖v‖ = 1) : Type :=
  Boca.BocaH K (stageBocaFiber m K ρ v hv)

/-- The concrete isometric inclusion into `stageBocaH`. -/
def stageBocaIncl (m : ℕ) (π : A →⋆ₐ[ℝ] (K →L[ℝ] K)) (ρ : A →⋆ₐ[ℝ] (D →L[ℝ] D))
    (v : D) (hv : ‖v‖ = 1) : K →L[ℝ] stageBocaH m K ρ v hv :=
  ((stageTower m K ρ v hv).base π).j

theorem stageBocaIncl_iso (m : ℕ) (π : A →⋆ₐ[ℝ] (K →L[ℝ] K)) (ρ : A →⋆ₐ[ℝ] (D →L[ℝ] D))
    (v : D) (hv : ‖v‖ = 1) :
    (stageBocaIncl m π ρ v hv).adjoint.comp (stageBocaIncl m π ρ v hv) = 1 :=
  ((stageTower m K ρ v hv).base π).iso

/-- The concrete UCP2 compression from `stageBocaH` back to `K`. -/
def stageBocaUCP (m : ℕ) (π : A →⋆ₐ[ℝ] (K →L[ℝ] K)) (ρ : A →⋆ₐ[ℝ] (D →L[ℝ] D))
    (v : D) (hv : ‖v‖ = 1) : UCP2 (stageBocaH m K ρ v hv) K :=
  (stageTower m K ρ v hv).Φ π

/-- Dilated diagonal representation of the finite stage-`m` alphabet. -/
def stageBocaLeft [FiniteDimensional ℝ K] (m : ℕ) {B : K →L[ℝ] K}
    (hv : IsSelfAdjoint B) (hB : ‖B‖ ≤ 2) (ρ : A →⋆ₐ[ℝ] (D →L[ℝ] D))
    (v : D) (hv_norm : ‖v‖ = 1) :
    (Knot m → ℝ) →⋆ₐ[ℝ] (stageBocaH m K ρ v hv_norm →L[ℝ] stageBocaH m K ρ v hv_norm) :=
  (stageTower m K ρ v hv_norm).pi₁ (stageKraus m hv hB) (stageKraus_sum m hv hB)

/-- Dilated `*-representation` of the companion algebra `A` (such as `C_2^{*4}`). -/
def stageBocaRight (m : ℕ) (π : A →⋆ₐ[ℝ] (K →L[ℝ] K)) (ρ : A →⋆ₐ[ℝ] (D →L[ℝ] D))
    (v : D) (hv_norm : ‖v‖ = 1) :
    A →⋆ₐ[ℝ] (stageBocaH m K ρ v hv_norm →L[ℝ] stageBocaH m K ρ v hv_norm) :=
  (stageTower m K ρ v hv_norm).pi₂ π

/-- The dilated rescaled stage-`m` coordinate operator. -/
def stageCoordOp [FiniteDimensional ℝ K] (m : ℕ) {B : K →L[ℝ] K}
    (hv : IsSelfAdjoint B) (hB : ‖B‖ ≤ 2) (ρ : A →⋆ₐ[ℝ] (D →L[ℝ] D))
    (v : D) (hv_norm : ‖v‖ = 1) :
    stageBocaH m K ρ v hv_norm →L[ℝ] stageBocaH m K ρ v hv_norm :=
  stageBocaLeft m hv hB ρ v hv_norm (stageCoord m)

theorem stageBoca_intertwine (m : ℕ) (π : A →⋆ₐ[ℝ] (K →L[ℝ] K))
    (ρ : A →⋆ₐ[ℝ] (D →L[ℝ] D)) (v : D) (hv_norm : ‖v‖ = 1) (a : A) (x : K) :
    stageBocaRight m π ρ v hv_norm a (stageBocaIncl m π ρ v hv_norm x) =
      stageBocaIncl m π ρ v hv_norm (π a x) :=
  (stageTower m K ρ v hv_norm).intertwine π a x

theorem stageBoca_compress₁ [FiniteDimensional ℝ K] (m : ℕ) {B : K →L[ℝ] K}
    (hv : IsSelfAdjoint B) (hB : ‖B‖ ≤ 2) (π : A →⋆ₐ[ℝ] (K →L[ℝ] K))
    (ρ : A →⋆ₐ[ℝ] (D →L[ℝ] D)) (v : D) (hv_norm : ‖v‖ = 1) (f : Knot m → ℝ) :
    stageBocaUCP m π ρ v hv_norm (stageBocaLeft m hv hB ρ v hv_norm f) =
      Boca.povm (Boca.effects (stageKraus m hv hB)) f :=
  (stageTower m K ρ v hv_norm).compress₁ (stageKraus m hv hB) π (stageKraus_sum m hv hB) f

theorem stageBoca_compress₂ (m : ℕ) (π : A →⋆ₐ[ℝ] (K →L[ℝ] K))
    (ρ : A →⋆ₐ[ℝ] (D →L[ℝ] D)) (v : D) (hv_norm : ‖v‖ = 1) (a : A) :
    stageBocaUCP m π ρ v hv_norm (stageBocaRight m π ρ v hv_norm a) = π a :=
  (stageTower m K ρ v hv_norm).compress₂ π a

theorem stageBoca_multiplicative_domain (m : ℕ) (π : A →⋆ₐ[ℝ] (K →L[ℝ] K))
    (ρ : A →⋆ₐ[ℝ] (D →L[ℝ] D)) (v : D) (hv_norm : ‖v‖ = 1) (a b : A)
    (S : stageBocaH m K ρ v hv_norm →L[ℝ] stageBocaH m K ρ v hv_norm) :
    stageBocaUCP m π ρ v hv_norm
        (stageBocaRight m π ρ v hv_norm a * S * stageBocaRight m π ρ v hv_norm b) =
      π a * stageBocaUCP m π ρ v hv_norm S * π b :=
  (stageTower m K ρ v hv_norm).multiplicative_domain π a b S

theorem stageBoca_lift [FiniteDimensional ℝ K] (m : ℕ) {B : K →L[ℝ] K}
    (hv : IsSelfAdjoint B) (hB : ‖B‖ ≤ 2) (π : A →⋆ₐ[ℝ] (K →L[ℝ] K))
    (ρ : A →⋆ₐ[ℝ] (D →L[ℝ] D)) (v : D) (hv_norm : ‖v‖ = 1) (s : Knot m → ℝ) (a d : A) :
    stageBocaUCP m π ρ v hv_norm
        (stageBocaRight m π ρ v hv_norm a +
          stageBocaLeft m hv hB ρ v hv_norm s * stageBocaRight m π ρ v hv_norm d +
          stageBocaRight m π ρ v hv_norm d * stageBocaLeft m hv hB ρ v hv_norm s) =
      π a + Boca.povm (Boca.effects (stageKraus m hv hB)) s * π d +
        π d * Boca.povm (Boca.effects (stageKraus m hv hB)) s :=
  (stageTower m K ρ v hv_norm).lift (stageKraus m hv hB) π (stageKraus_sum m hv hB) s a d

/-- Exact preservation of every alternating centered polynomial word under `stageBocaUCP`. -/
theorem stageBoca_alternating [FiniteDimensional ℝ K] (m : ℕ) {B : K →L[ℝ] K}
    (hv : IsSelfAdjoint B) (hB : ‖B‖ ≤ 2) (π : A →⋆ₐ[ℝ] (K →L[ℝ] K))
    (ρ : A →⋆ₐ[ℝ] (D →L[ℝ] D)) (v : D) (hv_norm : ‖v‖ = 1)
    (l : List (Boca.Tower.WordLetter (2 * (m + 2)) A))
    (halt : l.IsChain (fun a b => a.isLeft ≠ b.isLeft))
    (hc : ∀ a ∈ l, Boca.Tower.mean (stageMass m) (fun z => ⟪v, ρ z v⟫) a = 0) :
    stageBocaUCP m π ρ v hv_norm
        (l.map (Sum.elim (stageBocaLeft m hv hB ρ v hv_norm)
          (stageBocaRight m π ρ v hv_norm))).prod =
      (l.map (Boca.Tower.image (stageKraus m hv hB) π)).prod :=
  (stageTower m K ρ v hv_norm).alternating (stageKraus m hv hB) π (stageKraus_sum m hv hB)
    l halt hc

/-- Each stage-`m` coordinate projection compresses to an allowed cubic-fiber character
polynomial in `B`. -/
theorem stageBoca_effect [FiniteDimensional ℝ K] (m : ℕ) {B : K →L[ℝ] K}
    (hv : IsSelfAdjoint B) (hB : ‖B‖ ≤ 2) (π : A →⋆ₐ[ℝ] (K →L[ℝ] K))
    (ρ : A →⋆ₐ[ℝ] (D →L[ℝ] D)) (v : D) (hv_norm : ‖v‖ = 1) (i : Knot m) :
    stageBocaUCP m π ρ v hv_norm (stageBocaLeft m hv hB ρ v hv_norm (Pi.single i 1)) =
      Polynomial.aeval B (stagePoly m i) ∧ stagePoly m i ∈ allowedCharacters := by
  refine ⟨?_, stagePoly_allowed m i⟩
  rw [stageBoca_compress₁, Boca.povm_apply]
  rw [Finset.sum_eq_single i]
  · simp [stageKraus_effects]
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

theorem stageBoca_coord_compress [FiniteDimensional ℝ K] (m : ℕ) {B : K →L[ℝ] K}
    (hv : IsSelfAdjoint B) (hB : ‖B‖ ≤ 2) (π : A →⋆ₐ[ℝ] (K →L[ℝ] K))
    (ρ : A →⋆ₐ[ℝ] (D →L[ℝ] D)) (v : D) (hv_norm : ‖v‖ = 1) :
    stageBocaUCP m π ρ v hv_norm (stageCoordOp m hv hB ρ v hv_norm) =
      (1 / Degree8.scale) • Polynomial.aeval B (stageCoordPoly m) := by
  rw [stageCoordOp, stageBoca_compress₁, Boca.povm_apply, stageCoordPoly, map_sum,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [stageKraus_effects, stageCoord, map_smul, smul_smul, div_eq_inv_mul, one_div]

/-- Exact coordinate-shift error bound comparing `stageBocaUCP stageCoordOp` to
`(1 / Degree8.scale) • B`, governed by `CubicStage.loss`. -/
theorem stageBoca_coord_error [FiniteDimensional ℝ K] (m : ℕ) {B : K →L[ℝ] K}
    (hv : IsSelfAdjoint B) (hB : ‖B‖ ≤ 2) (π : A →⋆ₐ[ℝ] (K →L[ℝ] K))
    (ρ : A →⋆ₐ[ℝ] (D →L[ℝ] D)) (v : D) (hv_norm : ‖v‖ = 1) :
    ‖stageBocaUCP m π ρ v hv_norm (stageCoordOp m hv hB ρ v hv_norm) -
        (1 / Degree8.scale) • B‖ ≤
      6 * (CubicFiber.stage m).loss / Degree8.scale := by
  rw [stageBoca_coord_compress]
  have hsub : (1 / Degree8.scale) • Polynomial.aeval B (stageCoordPoly m) -
        (1 / Degree8.scale) • B =
      (1 / Degree8.scale) • Polynomial.aeval B (stageCoordPoly m - Polynomial.X) := by
    rw [map_sub, Polynomial.aeval_X, smul_sub]
  rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr scale_pos)]
  have hloss : 0 ≤ 6 * (CubicFiber.stage m).loss := by
    rw [stage_loss_eq]
    positivity
  have hnorm := norm_aeval_le_of_selfAdjoint hv (spectrum_toLinearMap_subset_domain hB)
    (stageCoordPoly m - Polynomial.X) hloss (stageCoordPoly_sub_X_bound m)
  calc
    (1 / Degree8.scale) * ‖Polynomial.aeval B (stageCoordPoly m - Polynomial.X)‖
      ≤ (1 / Degree8.scale) * (6 * (CubicFiber.stage m).loss) :=
        mul_le_mul_of_nonneg_left hnorm (one_div_pos.mpr scale_pos).le
    _ = 6 * (CubicFiber.stage m).loss / Degree8.scale := by ring

/-- Explicit `O(1 / (m + 1))` form of `stageBoca_coord_error`. -/
theorem stageBoca_coord_error_nat [FiniteDimensional ℝ K] (m : ℕ) {B : K →L[ℝ] K}
    (hv : IsSelfAdjoint B) (hB : ‖B‖ ≤ 2) (π : A →⋆ₐ[ℝ] (K →L[ℝ] K))
    (ρ : A →⋆ₐ[ℝ] (D →L[ℝ] D)) (v : D) (hv_norm : ‖v‖ = 1) :
    ‖stageBocaUCP m π ρ v hv_norm (stageCoordOp m hv hB ρ v hv_norm) -
        (1 / Degree8.scale) • B‖ ≤
      6 / ((m + 1 : ℝ) * Degree8.scale) := by
  have h := stageBoca_coord_error m hv hB π ρ v hv_norm
  rw [stage_loss_eq] at h
  have heq : 6 * (1 / (m + 1 : ℝ)) / Degree8.scale = 6 / ((m + 1 : ℝ) * Degree8.scale) := by
    rw [mul_one_div, div_div]
  rwa [heq] at h

theorem stageCoord_error_bound_tendsto :
    Tendsto (fun m : ℕ => (6 : ℝ) / ((m + 1 : ℝ) * Degree8.scale)) atTop (𝓝 0) := by
  have h : (fun m : ℕ => (6 : ℝ) / ((m + 1 : ℝ) * Degree8.scale)) =
      fun m : ℕ => (6 / Degree8.scale) * (1 / ((m : ℝ) + 1)) := by
    funext m
    rw [div_mul_div_comm, mul_one, mul_comm Degree8.scale]
  rw [h]
  simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (6 / Degree8.scale)

theorem stageBoca_coord_error_tendsto [FiniteDimensional ℝ K] {B : K →L[ℝ] K}
    (hv : IsSelfAdjoint B) (hB : ‖B‖ ≤ 2) (π : A →⋆ₐ[ℝ] (K →L[ℝ] K))
    (ρ : A →⋆ₐ[ℝ] (D →L[ℝ] D)) (v : D) (hv_norm : ‖v‖ = 1) :
    Tendsto (fun m => ‖stageBocaUCP m π ρ v hv_norm (stageCoordOp m hv hB ρ v hv_norm) -
        (1 / Degree8.scale) • B‖) atTop (𝓝 0) :=
  squeeze_zero (fun _ => norm_nonneg _)
    (fun m => stageBoca_coord_error_nat m hv hB π ρ v hv_norm)
    stageCoord_error_bound_tendsto

/-- Packaged cubic-stage Boca free-product dilation theorem combining `Boca.polynomial_kraus`,
`Boca.boca`, allowed-character membership, alternating word preservation, and the coordinate
error bound. -/
theorem stageBoca [FiniteDimensional ℝ K] (m : ℕ) {B : K →L[ℝ] K}
    (hv : IsSelfAdjoint B) (hB : ‖B‖ ≤ 2) (π : A →⋆ₐ[ℝ] (K →L[ℝ] K))
    (ρ : A →⋆ₐ[ℝ] (D →L[ℝ] D)) (v : D) (hv_norm : ‖v‖ = 1) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (ι : K →L[ℝ] H) (hi : ι.adjoint.comp ι = 1)
      (p : (Knot m → ℝ) →⋆ₐ[ℝ] (H →L[ℝ] H)) (r : A →⋆ₐ[ℝ] (H →L[ℝ] H)),
      let Ψ := stinespring_ucp2 ι hi
      (∀ i, Ψ (p (Pi.single i 1)) = Polynomial.aeval B (stagePoly m i) ∧
        stagePoly m i ∈ allowedCharacters) ∧
      (∀ a x, r a (ι x) = ι (π a x)) ∧
      (∀ a, Ψ (r a) = π a) ∧
      (∀ a b S, Ψ (r a * S * r b) = π a * Ψ S * π b) ∧
      ‖Ψ (p (stageCoord m)) - (1 / Degree8.scale) • B‖ ≤
        6 / ((m + 1 : ℝ) * Degree8.scale) ∧
      ∀ l : List (Boca.Tower.WordLetter (2 * (m + 2)) A),
        l.IsChain (fun a b => a.isLeft ≠ b.isLeft) →
        (∀ a ∈ l, Boca.Tower.mean (stageMass m) (fun z => ⟪v, ρ z v⟫) a = 0) →
        Ψ (l.map (Sum.elim p r)).prod =
          (l.map (Boca.Tower.image (stageKraus m hv hB) π)).prod :=
  ⟨stageBocaH m K ρ v hv_norm, inferInstance, inferInstance, inferInstance,
    stageBocaIncl m π ρ v hv_norm, stageBocaIncl_iso m π ρ v hv_norm,
    stageBocaLeft m hv hB ρ v hv_norm, stageBocaRight m π ρ v hv_norm,
    stageBoca_effect m hv hB π ρ v hv_norm, stageBoca_intertwine m π ρ v hv_norm,
    stageBoca_compress₂ m π ρ v hv_norm, stageBoca_multiplicative_domain m π ρ v hv_norm,
    stageBoca_coord_error_nat m hv hB π ρ v hv_norm,
    stageBoca_alternating m hv hB π ρ v hv_norm⟩

/-- Shifted matrix trace-Jensen inequality for the stage-`m` Boca UCP compression onto `ℝ^d`. -/
theorem stageBoca_trace_jensen {d : ℕ} (m : ℕ)
    (π : A →⋆ₐ[ℝ] (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (ρ : A →⋆ₐ[ℝ] (D →L[ℝ] D)) (v : D) (hv_norm : ‖v‖ = 1)
    {Y : stageBocaH m (EuclideanSpace ℝ (Fin d)) ρ v hv_norm →L[ℝ]
      stageBocaH m (EuclideanSpace ℝ (Fin d)) ρ v hv_norm}
    {M : ℝ}
    (hp : (M • (1 : stageBocaH m (EuclideanSpace ℝ (Fin d)) ρ v hv_norm →L[ℝ]
      stageBocaH m (EuclideanSpace ℝ (Fin d)) ρ v hv_norm) + Y).IsPositive)
    (k : ℕ) :
    let Φ := stageBocaUCP m π ρ v hv_norm
    Frame.τ ((M • (1 : Frame.Mat d) + Φ.matrix Y) ^ k) ≤
      Frame.τ (Φ.matrix ((M • (1 : stageBocaH m (EuclideanSpace ℝ (Fin d)) ρ v hv_norm →L[ℝ]
        stageBocaH m (EuclideanSpace ℝ (Fin d)) ρ v hv_norm) + Y) ^ k)) :=
  trace_jensen_shift (stageBocaUCP m π ρ v hv_norm) hp k

/-- Rectangular matrix-input trace-Jensen inequality (`trace_jensen_matrix`) for any finite
UCP compression between matrix algebras. -/
theorem stageBoca_trace_jensen_matrix {n d : ℕ}
    (Ψ : UCP2 (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin d)))
    {Y : Frame.Mat n} {M : ℝ} (hp : (M • (1 : Frame.Mat n) + Y).PosSemidef) (k : ℕ) :
    Frame.τ ((M • (1 : Frame.Mat d) + Ψ.matrix ((coords n).symm Y)) ^ k) ≤
      Frame.τ (Ψ.matrix ((coords n).symm ((M • (1 : Frame.Mat n) + Y) ^ k))) :=
  trace_jensen_matrix Ψ hp k

/-- Frame moment chain for the stage-`m` Boca UCP compression onto `ℝ^d`. -/
theorem stageBoca_frame_moment_chain {d : ℕ} (m : ℕ)
    (π : A →⋆ₐ[ℝ] (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (ρ : A →⋆ₐ[ℝ] (D →L[ℝ] D)) (v : D) (hv_norm : ‖v‖ = 1)
    {F : Frame.Mat d} (hF : F.PosSemidef) (hτ : Frame.τ F = 1)
    (Y : stageBocaH m (EuclideanSpace ℝ (Fin d)) ρ v hv_norm →L[ℝ]
      stageBocaH m (EuclideanSpace ℝ (Fin d)) ρ v hv_norm) (k : ℕ) :
    let Φ := stageBocaUCP m π ρ v hv_norm
    |Frame.τ (F * Φ.matrix Y)| ^ (2 * k) ≤
      Real.sqrt (Frame.τ (F ^ 2) * Frame.τ (Φ.matrix ((Y.adjoint * Y) ^ (2 * k)))) :=
  ucp_frame_moment_chain (stageBocaUCP m π ρ v hv_norm) hF hτ Y k

end StageBoca

/-! ## Scaled cubic-stage spectral-edge convergence on the concrete free product -/

section FreeProductConvergence

/-- Concrete reduced free product of `TreeH` (`C_2^{*4}`) with `L^2(uniform01)`. -/
abbrev FreeTreeH : Type := Realization.H uniform01

/-- The four concrete tree involution generators acting on `FreeTreeH`. -/
def treeGenerators : Fin 4 → FreeTreeH →L[ℝ] FreeTreeH :=
  Realization.generator uniform01

/-- The rescaled stage-`m` quantile multiplier acting on `FreeTreeH`. -/
def stageMultiplier (m : ℕ) : FreeTreeH →L[ℝ] FreeTreeH :=
  reducedMultiplier uniform01 (scaledStageQuantileLp m)

/-- The limiting `Degree8.dilationLaw` quantile multiplier acting on `FreeTreeH`. -/
def dilationMultiplier : FreeTreeH →L[ℝ] FreeTreeH :=
  reducedMultiplier uniform01 (quantileLp Realization.dilation_interval)

theorem treeGenerators_symm (c : Fin 4) : SymOp (treeGenerators c) :=
  (Realization.generator_properties uniform01 c).1

theorem treeGenerators_involution (c : Fin 4) : treeGenerators c * treeGenerators c = 1 :=
  (Realization.generator_properties uniform01 c).2.1

theorem treeGenerators_orthogonal (c : Fin 4) (x y : FreeTreeH) :
    ⟪treeGenerators c x, treeGenerators c y⟫ = ⟪x, y⟫ :=
  (Realization.generator_properties uniform01 c).2.2 x y

/-- Operator-norm convergence of any nc-polynomial on `FreeTreeH` for arbitrary fixed tree
generators `A` and the rescaled stage-`m` quantile multiplier. -/
theorem stage_tree_norm_tendsto (A : Fin 4 → FreeTreeH →L[ℝ] FreeTreeH) (P : NCPoly 4) :
    Tendsto (fun m => ‖evalPoly A (stageMultiplier m) P‖) atTop
      (𝓝 ‖evalPoly A dilationMultiplier P‖) :=
  scaledStage_reducedMultiplier_norm_tendsto A P

/-- Operator convergence of any nc-polynomial evaluated on the four concrete tree involutions
and the rescaled stage-`m` quantile multiplier. -/
theorem scaledStage_freeProd_evalPoly_tendsto (P : NCPoly 4) :
    Tendsto (fun m => evalPoly treeGenerators (stageMultiplier m) P) atTop
      (𝓝 (evalPoly treeGenerators dilationMultiplier P)) :=
  scaledStage_evalPoly_tendsto treeGenerators (reducedMultiplier uniform01) P

/-- Operator-norm convergence of any nc-polynomial evaluated on the four concrete tree involutions
and the rescaled stage-`m` quantile multiplier. -/
theorem scaledStage_freeProd_norm_tendsto (P : NCPoly 4) :
    Tendsto (fun m => ‖evalPoly treeGenerators (stageMultiplier m) P‖) atTop
      (𝓝 ‖evalPoly treeGenerators dilationMultiplier P‖) :=
  scaledStage_reducedMultiplier_norm_tendsto treeGenerators P

/-- Iterated weak-* limit state on the concrete reduced free product `FreeTreeH` carrying
`C_2^{*4} * L^∞(Degree8.dilationLaw)`. -/
theorem scaledStage_freeProd_exists_iterated_limit_state {l : Filter ℕ}
    (D : ℕ → MatrixFrames (NCPoly 4))
    (h : ∀ m, (D m).MomentBounds l (unitPoly 4)
      (evalPoly treeGenerators (stageMultiplier m)))
    (hl : l ≤ atTop) {p : ℕ → ℕ} (hp : Tendsto p atTop l) :
    ∃ (σ : ℕ → ℕ → ℕ) (τ : ℕ → ℕ) (val : ℕ → NCPoly 4 → ℝ)
      (ρ : (FreeTreeH →L[ℝ] FreeTreeH) →L[ℝ] ℝ),
      (∀ m, StrictMono (σ m)) ∧ StrictMono τ ∧ ρ 1 = 1 ∧ ‖ρ‖ ≤ 1 ∧
      (∀ T : FreeTreeH →L[ℝ] FreeTreeH, PosOp T → 0 ≤ ρ T) ∧
      (∀ m x, Tendsto (fun k => (D m).sample (p (σ m k)) x) atTop (𝓝 (val m x))) ∧
      ∀ x, Tendsto (fun k => val (τ k) x) atTop
        (𝓝 (ρ (evalPoly treeGenerators dilationMultiplier x))) :=
  scaledStage_exists_iterated_limit_state treeGenerators (reducedMultiplier uniform01) D h hl hp

/-! ### Quantile representation of `VertexAlgebra` on `FreeTreeH` -/

theorem dilationQuantile_memLp (f : VertexAlgebra) :
    MemLp (fun u => f (Realization.clip (quantile Degree8.dilationLaw u))) ⊤ uniform01 := by
  refine MemLp.of_bound ?_ ‖f‖ (Eventually.of_forall fun u => ?_)
  · exact ((f.continuous.comp Realization.clip_cont).measurable.comp
      (measurable_quantile Degree8.dilationLaw)).aestronglyMeasurable
  · exact f.norm_coe_le_norm _

/-- Pullback of a continuous interval function along `quantile Degree8.dilationLaw` in
`L^∞(uniform01)`. -/
def dilationQuantileLp (f : VertexAlgebra) : Lp ℝ ⊤ uniform01 :=
  (dilationQuantile_memLp f).toLp _

theorem dilationQuantileLp_ae (f : VertexAlgebra) :
    ∀ᵐ u ∂uniform01,
      dilationQuantileLp f u = f (Realization.clip (quantile Degree8.dilationLaw u)) :=
  (dilationQuantile_memLp f).coeFn_toLp

theorem dilationQuantileLp_vertexCoord :
    dilationQuantileLp vertexCoord = quantileLp Realization.dilation_interval := by
  apply Lp.ext
  have hu : ∀ᵐ u ∂uniform01, u ∈ Set.Ioo (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  filter_upwards [hu, dilationQuantileLp_ae vertexCoord,
    quantileLp_ae Realization.dilation_interval] with u hmem hd hq
  rw [hd, hq, Realization.clip_eq (quantile_mem_Icc Realization.dilation_interval hmem)]
  rfl

/-- Multiplication representation of `VertexAlgebra` on `L^2(uniform01)` via
`quantile Degree8.dilationLaw`. -/
def dilationMulL2 :
    VertexAlgebra →ₐ[ℝ] (Realization.VertexH uniform01 →L[ℝ] Realization.VertexH uniform01) where
  toFun f := multiplicationL2 uniform01 (dilationQuantileLp f)
  map_one' := by
    refine ContinuousLinearMap.ext fun v => Lp.ext ?_
    change ⇑(multiplicationL2 uniform01 (dilationQuantileLp 1) v) =ᵐ[uniform01] ⇑v
    filter_upwards [multiplicationL2_ae (dilationQuantileLp 1) v,
      dilationQuantileLp_ae 1] with u hu h1
    rw [hu, h1]
    simp
  map_zero' := by
    refine ContinuousLinearMap.ext fun v => Lp.ext ?_
    change ⇑(multiplicationL2 uniform01 (dilationQuantileLp 0) v) =ᵐ[uniform01]
      ⇑(0 : Realization.VertexH uniform01)
    filter_upwards [multiplicationL2_ae (dilationQuantileLp 0) v,
      dilationQuantileLp_ae 0,
      Lp.coeFn_zero (μ := uniform01) (p := 2) (E := ℝ)] with u hu h0 hz
    rw [hu, h0, hz]
    simp
  map_mul' f g := by
    refine ContinuousLinearMap.ext fun v => Lp.ext ?_
    change ⇑(multiplicationL2 uniform01 (dilationQuantileLp (f * g)) v) =ᵐ[uniform01]
      ⇑(multiplicationL2 uniform01 (dilationQuantileLp f)
        (multiplicationL2 uniform01 (dilationQuantileLp g) v))
    filter_upwards [multiplicationL2_ae (dilationQuantileLp (f * g)) v,
      multiplicationL2_ae (dilationQuantileLp f)
        (multiplicationL2 uniform01 (dilationQuantileLp g) v),
      multiplicationL2_ae (dilationQuantileLp g) v,
      dilationQuantileLp_ae (f * g), dilationQuantileLp_ae f, dilationQuantileLp_ae g]
      with u hfg hf hg qfg qf qg
    rw [hfg, hf, hg, qfg, qf, qg, mul_apply, mul_assoc]
  map_add' f g := by
    refine ContinuousLinearMap.ext fun v => Lp.ext ?_
    change ⇑(multiplicationL2 uniform01 (dilationQuantileLp (f + g)) v) =ᵐ[uniform01]
      ⇑(multiplicationL2 uniform01 (dilationQuantileLp f) v +
        multiplicationL2 uniform01 (dilationQuantileLp g) v)
    filter_upwards [multiplicationL2_ae (dilationQuantileLp (f + g)) v,
      multiplicationL2_ae (dilationQuantileLp f) v,
      multiplicationL2_ae (dilationQuantileLp g) v,
      Lp.coeFn_add (multiplicationL2 uniform01 (dilationQuantileLp f) v)
        (multiplicationL2 uniform01 (dilationQuantileLp g) v),
      dilationQuantileLp_ae (f + g), dilationQuantileLp_ae f, dilationQuantileLp_ae g]
      with u hfg hf hg hadd qfg qf qg
    rw [hfg, hadd, Pi.add_apply, hf, hg, qfg, qf, qg, add_apply, add_mul]
  commutes' c := by
    refine ContinuousLinearMap.ext fun v => Lp.ext ?_
    change ⇑(multiplicationL2 uniform01 (dilationQuantileLp (algebraMap ℝ VertexAlgebra c)) v)
      =ᵐ[uniform01] ⇑(c • v)
    filter_upwards [multiplicationL2_ae (dilationQuantileLp (algebraMap ℝ VertexAlgebra c)) v,
      dilationQuantileLp_ae (algebraMap ℝ VertexAlgebra c),
      Lp.coeFn_smul c v] with u hu hc hs
    rw [hu, hc, hs, Pi.smul_apply, smul_eq_mul]
    rfl

theorem dilationMulL2_ae (f : VertexAlgebra) (v : Realization.VertexH uniform01) :
    ∀ᵐ u ∂uniform01,
      dilationMulL2 f v u = f (Realization.clip (quantile Degree8.dilationLaw u)) * v u := by
  filter_upwards [multiplicationL2_ae (dilationQuantileLp f) v,
    dilationQuantileLp_ae f] with u hu hf
  change (multiplicationL2 uniform01 (dilationQuantileLp f) v) u = _
  rw [hu, hf]

theorem dilationMulL2_symm (f : VertexAlgebra) : SymOp (dilationMulL2 f) := by
  intro v w
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [dilationMulL2_ae f v, dilationMulL2_ae f w] with u hv hw
  rw [Real.inner_apply, Real.inner_apply, hv, hw]
  ring

theorem dilationMulL2_pos (f : VertexAlgebra) (hf : ∀ z, 0 ≤ f z) :
    PosOp (dilationMulL2 f) := by
  intro v
  rw [L2.inner_def]
  apply integral_nonneg_of_ae
  filter_upwards [dilationMulL2_ae f v] with u hv
  rw [Real.inner_apply, hv, mul_left_comm]
  exact mul_nonneg (hf _) (mul_self_nonneg _)

theorem dilationMulL2_unitVector_state (f : VertexAlgebra) :
    ⟪Realization.unitVector uniform01, dilationMulL2 f (Realization.unitVector uniform01)⟫ =
      ∫ t, f (Realization.clip t) ∂Degree8.dilationLaw := by
  rw [L2.inner_def]
  have h1 : (∫ u, ⟪Realization.unitVector uniform01 u,
        dilationMulL2 f (Realization.unitVector uniform01) u⟫ ∂uniform01) =
      ∫ u, f (Realization.clip (quantile Degree8.dilationLaw u)) ∂uniform01 := by
    apply integral_congr_ae
    filter_upwards [dilationMulL2_ae f (Realization.unitVector uniform01),
      Lp.coeFn_const 2 uniform01 (1 : ℝ)] with u hu h1
    rw [Real.inner_apply, hu, Realization.unitVector, h1]
    simp
  rw [h1]
  have h2 := integral_map (μ := uniform01)
    (measurable_quantile Degree8.dilationLaw).aemeasurable
    (f.continuous.comp Realization.clip_cont).aestronglyMeasurable
  rw [quantile_map_eq] at h2
  exact h2.symm

/-- Quantile-coupled representation of `VertexAlgebra` on `FreeTreeH` realizing
`Degree8.dilationLaw` and extending `dilationMultiplier`. -/
def dilationVertexRep : VertexAlgebra →ₐ[ℝ] (FreeTreeH →L[ℝ] FreeTreeH) :=
  (Realization.transport
      (Realization.rotate (Realization.vertexBasis uniform01)
        (Realization.emptyLetter uniform01))).comp
    ((Realization.amplify _).comp dilationMulL2)

theorem dilationVertexRep_vertexCoord :
    dilationVertexRep vertexCoord = dilationMultiplier := by
  change Realization.transport
      (Realization.rotate (Realization.vertexBasis uniform01) (Realization.emptyLetter uniform01))
      (Realization.amplify _ (multiplicationL2 uniform01 (dilationQuantileLp vertexCoord))) =
    Realization.transport
      (Realization.rotate (Realization.vertexBasis uniform01) (Realization.emptyLetter uniform01))
      (Realization.amplify _
        (multiplicationL2 uniform01 (quantileLp Realization.dilation_interval)))
  rw [dilationQuantileLp_vertexCoord]

theorem dilationVertexRep_compression (f : VertexAlgebra) (x y : FreeTreeH) :
    ⟪Realization.P₂ uniform01 x, dilationVertexRep f (Realization.P₂ uniform01 y)⟫ =
      (∫ t, f (Realization.clip t) ∂Degree8.dilationLaw) *
        ⟪Realization.P₂ uniform01 x, Realization.P₂ uniform01 y⟫ := by
  let U := Realization.rotate (Realization.vertexBasis uniform01)
    (Realization.emptyLetter uniform01)
  let e := Realization.vertexBasis uniform01 (Realization.emptyLetter uniform01)
  let Q := Realization.amplify (Realization.TreeTail (Realization.emptyLetter uniform01))
    (Realization.vacuum e)
  have he : ⟪e, e⟫ = 1 := Realization.basis_unit _ _
  have hs : ⟪e, dilationMulL2 f e⟫ = ∫ t, f (Realization.clip t) ∂Degree8.dilationLaw := by
    rw [show e = Realization.unitVector uniform01 from Realization.vertexBasis_empty uniform01,
      dilationMulL2_unitVector_state]
  change ⟪Realization.transport U Q x,
      Realization.transport U (Realization.amplify _ (dilationMulL2 f))
        (Realization.transport U Q y)⟫ =
    _ * ⟪Realization.transport U Q x, Realization.transport U Q y⟫
  rw [← U.inner_map_map (Realization.transport U Q x),
    ← U.inner_map_map (Realization.transport U Q x) (Realization.transport U Q y),
    Realization.transport_apply, Realization.transport_apply, Realization.transport_apply, ← hs]
  exact Realization.vacuum_compression he _ _ _

theorem dilationVertexRep_scalarCompression :
    ScalarCompression dilationVertexRep (Realization.P₂ uniform01)
      (fun f => ∫ t, f t ∂Degree8.dilationLaw) := by
  refine ⟨fun f => Realization.transport_symm (Realization.amplify_symm (dilationMulL2_symm f) _) _,
    fun f hf => Realization.transport_pos (Realization.amplify_pos (dilationMulL2_pos f hf) _) _,
    fun f hf x => ?_⟩
  rw [dilationVertexRep_compression]
  congr 1
  apply integral_congr_ae
  filter_upwards [Realization.dilation_interval] with t ht
  rw [Realization.clip_eq ht]
  rfl

end FreeProductConvergence

/-! ## Concrete Row 7 (`0.66605`) positive-state contradiction bridge -/

section Row7Bridge

/-- Noncommutative multiplication on `NCPoly 4` by word concatenation. -/
def ncMul (P Q : NCPoly 4) : NCPoly 4 :=
  ∑ w ∈ P.support, ∑ v ∈ Q.support, (P w * Q v) • Finsupp.single (w ++ v) 1

/-- Generator monomial for the `c`-th tree involution in `NCPoly 4`. -/
def genPoly (c : Fin 4) : NCPoly 4 := Finsupp.single [some c] 1

/-- Monomial for the moving vertex coordinate in `NCPoly 4`. -/
def varPoly : NCPoly 4 := Finsupp.single [none] 1

/-- Word monomial for a list of tree generators in `NCPoly 4`. -/
def stringPoly (cs : List (Fin 4)) : NCPoly 4 := Finsupp.single (cs.map some) 1

theorem evalWord_append {r : ℕ} {𝒜 : Type*} [NormedRing 𝒜] (A : Fin r → 𝒜) (V : 𝒜)
    (w v : NCWord r) : evalWord A V (w ++ v) = evalWord A V w * evalWord A V v := by
  rw [evalWord, evalWord, evalWord, List.map_append, List.prod_append]

theorem evalPoly_single {r : ℕ} {𝒜 : Type*} [NormedRing 𝒜] [NormedAlgebra ℝ 𝒜]
    (A : Fin r → 𝒜) (V : 𝒜) (w : NCWord r) :
    evalPoly A V (Finsupp.single w 1) = evalWord A V w := by
  simp [evalPoly, Finsupp.linearCombination_single]

theorem evalPoly_genPoly {𝒜 : Type*} [NormedRing 𝒜] [NormedAlgebra ℝ 𝒜]
    (A : Fin 4 → 𝒜) (V : 𝒜) (c : Fin 4) : evalPoly A V (genPoly c) = A c := by
  simp [genPoly, evalPoly_single, evalWord]

theorem evalPoly_varPoly {𝒜 : Type*} [NormedRing 𝒜] [NormedAlgebra ℝ 𝒜]
    (A : Fin 4 → 𝒜) (V : 𝒜) : evalPoly A V varPoly = V := by
  simp [varPoly, evalPoly_single, evalWord]

theorem evalPoly_ncMul {𝒜 : Type*} [NormedRing 𝒜] [NormedAlgebra ℝ 𝒜]
    (A : Fin 4 → 𝒜) (V : 𝒜) (P Q : NCPoly 4) :
    evalPoly A V (ncMul P Q) = evalPoly A V P * evalPoly A V Q := by
  rw [ncMul, map_sum]
  simp only [map_sum, map_smul, evalPoly_single, evalWord_append, ← smul_mul_smul_comm]
  simp only [evalPoly, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_mul,
    Finset.mul_sum]
  exact Finset.sum_comm

private theorem stringOp_append (as bs : List (Fin 4)) :
    Realization.stringOp (as ++ bs) =
      Realization.stringOp as * Realization.stringOp bs := by
  induction as with
  | nil => simp [Realization.stringOp]
  | cons c as ih =>
    simp only [List.cons_append, Realization.stringOp, ih, mul_assoc]

private theorem adjoint_stringOp (cs : List (Fin 4)) :
    ContinuousLinearMap.adjoint (Realization.stringOp cs) =
      Realization.stringOp cs.reverse := by
  induction cs with
  | nil => simp [Realization.stringOp]
  | cons c cs ih =>
    have hc : star (Realization.S c) = Realization.S c :=
      isSelfAdjoint_iff_isSymmetric.mpr (Realization.S_symm c)
    rw [Realization.stringOp, ← star_eq_adjoint, star_mul, hc, star_eq_adjoint, ih,
      List.reverse_cons, stringOp_append, Realization.stringOp, Realization.stringOp, mul_one]

private theorem adjoint_shellOp :
    ContinuousLinearMap.adjoint Realization.shellOp =
      (Degree8.kernel 0 : ℝ) • (1 : Realization.TreeH →L[ℝ] Realization.TreeH) +
        (Degree8.kernel 1 : ℝ) • (∑ c : Fin 4, Realization.S c) +
        ∑ k ∈ Finset.range 7, (Degree8.kernel (k + 2) : ℝ) •
          ∑ p ∈ Finset.univ.filter (fun p : Fin 4 × Fin 4 => p.1 ≠ p.2),
            Realization.stringOp (altWordList p.1 p.2 (k + 2)).reverse := by
  have hS (c : Fin 4) : star (Realization.S c) = Realization.S c :=
    isSelfAdjoint_iff_isSymmetric.mpr (Realization.S_symm c)
  rw [← star_eq_adjoint, Realization.shellOp]
  simp only [star_add, star_smul, star_trivial, star_one, star_sum, hS]
  simp only [star_eq_adjoint, adjoint_stringOp]

/-- Noncommutative polynomial representing `Realization.shellOp`. -/
def shellPoly : NCPoly 4 :=
  (Degree8.kernel 0 : ℝ) • unitPoly 4 +
    (Degree8.kernel 1 : ℝ) • (∑ c : Fin 4, genPoly c) +
    ∑ k ∈ Finset.range 7, (Degree8.kernel (k + 2) : ℝ) •
      ∑ p ∈ Finset.univ.filter (fun p : Fin 4 × Fin 4 => p.1 ≠ p.2),
        stringPoly (altWordList p.1 p.2 (k + 2))

/-- Noncommutative polynomial representing `adjoint Realization.shellOp`. -/
def shellAdjPoly : NCPoly 4 :=
  (Degree8.kernel 0 : ℝ) • unitPoly 4 +
    (Degree8.kernel 1 : ℝ) • (∑ c : Fin 4, genPoly c) +
    ∑ k ∈ Finset.range 7, (Degree8.kernel (k + 2) : ℝ) •
      ∑ p ∈ Finset.univ.filter (fun p : Fin 4 × Fin 4 => p.1 ≠ p.2),
        stringPoly (altWordList p.1 p.2 (k + 2)).reverse

/-- Noncommutative polynomial representing `Realization.precisionOp`. -/
def precisionPoly : NCPoly 4 :=
  ((Degree8.r : ℝ) / 2) • (shellPoly + shellAdjPoly)

/-- Noncommutative polynomial representing `Realization.D₁`. -/
def D₁Poly : NCPoly 4 :=
  ((Degree8.gam : ℝ) / 2) • unitPoly 4 + ((Degree8.eta : ℝ) / 4) • ∑ c : Fin 4, genPoly c

/-- Noncommutative polynomial representing `Realization.correction D₁`. -/
def correctionPoly : NCPoly 4 :=
  (Degree8.m2 : ℝ) • unitPoly 4 + (Degree8.m1 : ℝ) • D₁Poly +
    ncMul D₁Poly ((Degree8.m1 : ℝ) • unitPoly 4 + (Degree8.m0 : ℝ) • D₁Poly)

/-- Noncommutative polynomial representing `Realization.D₀`. -/
def D₀Poly : NCPoly 4 :=
  (Degree8.z : ℝ) • unitPoly 4 - precisionPoly - correctionPoly

/-- Noncommutative polynomial representing the degree-eight comparison model
`D₀ + V * D₁ + D₁ * V`. -/
def modelPoly : NCPoly 4 :=
  D₀Poly + ncMul varPoly D₁Poly + ncMul D₁Poly varPoly

private theorem evalPoly_stringPoly (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (V : Realization.H μ →L[ℝ] Realization.H μ) (cs : List (Fin 4)) :
    evalPoly (Realization.generator μ) V (stringPoly cs) =
      Realization.amplify _ (Realization.stringOp cs) := by
  rw [stringPoly, evalPoly_single]
  induction cs with
  | nil => simp [evalWord, Realization.stringOp]
  | cons c cs ih =>
    rw [List.map_cons, evalWord, List.map_cons, List.prod_cons, Option.elim_some]
    change Realization.generator μ c * evalWord (Realization.generator μ) V (cs.map some) = _
    rw [ih, Realization.generator, Realization.stringOp, map_mul]

theorem evalPoly_shellPoly (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (V : Realization.H μ →L[ℝ] Realization.H μ) :
    evalPoly (Realization.generator μ) V shellPoly =
      Realization.amplify _ Realization.shellOp := by
  simp only [shellPoly, Realization.shellOp, map_add, map_smul, map_sum, evalPoly_unit,
    evalPoly_genPoly, evalPoly_stringPoly, map_one, Realization.generator]

theorem evalPoly_shellAdjPoly (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (V : Realization.H μ →L[ℝ] Realization.H μ) :
    evalPoly (Realization.generator μ) V shellAdjPoly =
      Realization.amplify _ (ContinuousLinearMap.adjoint Realization.shellOp) := by
  rw [adjoint_shellOp]
  simp only [shellAdjPoly, map_add, map_smul, map_sum, evalPoly_unit, evalPoly_genPoly,
    evalPoly_stringPoly, map_one, Realization.generator]

theorem evalPoly_precisionPoly (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (V : Realization.H μ →L[ℝ] Realization.H μ) :
    evalPoly (Realization.generator μ) V precisionPoly =
      Realization.amplify _ Realization.precisionOp := by
  simp only [precisionPoly, Realization.precisionOp, map_smul, map_add,
    evalPoly_shellPoly, evalPoly_shellAdjPoly]

theorem evalPoly_D₁Poly (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (V : Realization.H μ →L[ℝ] Realization.H μ) :
    evalPoly (Realization.generator μ) V D₁Poly = Realization.D₁ μ := by
  simp only [D₁Poly, Realization.D₁, Realization.D, map_add, map_smul, map_sum,
    evalPoly_unit, evalPoly_genPoly, map_one, Realization.generator]

theorem evalPoly_correctionPoly (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (V : Realization.H μ →L[ℝ] Realization.H μ) :
    evalPoly (Realization.generator μ) V correctionPoly =
      Realization.correction (Realization.D₁ μ) := by
  simp only [correctionPoly, Realization.correction, map_add, map_smul, evalPoly_unit,
    evalPoly_ncMul, evalPoly_D₁Poly]

theorem evalPoly_D₀Poly (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (V : Realization.H μ →L[ℝ] Realization.H μ) :
    evalPoly (Realization.generator μ) V D₀Poly = Realization.D₀ μ := by
  simp only [D₀Poly, Realization.D₀, Realization.zeroth, map_sub, map_smul, evalPoly_unit,
    evalPoly_precisionPoly, evalPoly_correctionPoly]

theorem evalPoly_modelPoly (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (V : Realization.H μ →L[ℝ] Realization.H μ) :
    evalPoly (Realization.generator μ) V modelPoly =
      Realization.D₀ μ + V * Realization.D₁ μ + Realization.D₁ μ * V := by
  simp only [modelPoly, map_add, evalPoly_D₀Poly, evalPoly_ncMul, evalPoly_varPoly,
    evalPoly_D₁Poly]

/-- The degree-eight comparison model operator on `FreeTreeH` with the quantile-coupled
`Degree8.dilationLaw` multiplier. -/
def dilatedModel : FreeTreeH →L[ℝ] FreeTreeH :=
  Realization.D₀ uniform01 + dilationMultiplier * Realization.D₁ uniform01 +
    Realization.D₁ uniform01 * dilationMultiplier

theorem evalPoly_modelPoly_dilated :
    evalPoly treeGenerators dilationMultiplier modelPoly = dilatedModel :=
  evalPoly_modelPoly uniform01 dilationMultiplier

theorem evalPoly_modelPoly_dilationLaw :
    evalPoly (Realization.generator Degree8.dilationLaw)
        (Realization.Z Degree8.dilationLaw vertexCoord) modelPoly =
      Realization.model Degree8.dilationLaw :=
  evalPoly_modelPoly Degree8.dilationLaw (Realization.Z Degree8.dilationLaw vertexCoord)

/-- Unconditional quadratic-form upper bound for `dilatedModel` on `FreeTreeH`, via the
unconditional `122×122` Fejér–Riesz Gram-matrix bound `Realization.product_hinner_unconditional`
and `free_semicircle_matrix_test`. -/
theorem dilatedModel_quad_le (x : FreeTreeH) :
    ⟪x, dilatedModel x⟫ ≤ (Degree8.z : ℝ) * ⟪x, x⟫ := by
  have h := free_semicircle_matrix_test (Ainv := Realization.inverse uniform01)
    (Z := dilationVertexRep) (Realization.first_proj uniform01)
    (Realization.second_proj uniform01) (Realization.projection_cover uniform01)
    Degree8.outerMatrix_posDef (Realization.D₀_symm uniform01) (Realization.D₁_symm uniform01)
    (Realization.product_pos uniform01) (Realization.product_right_inverse uniform01)
    (Realization.product_hinner_unconditional uniform01)
    (.inr ⟨Degree8.dilationLaw, inferInstance, Degree8.dilation_symmetric,
      Degree8.dilation_support, Degree8.dilation_variance_le,
      dilationVertexRep_scalarCompression⟩) x
  simp only [dilatedModel, add_apply, mul_apply_eq_comp, ← dilationVertexRep_vertexCoord]
  exact h

theorem dilatedModel_posOp :
    PosOp ((Degree8.z : ℝ) • (1 : FreeTreeH →L[ℝ] FreeTreeH) - dilatedModel) := by
  intro x
  simp only [sub_apply, smul_apply, one_apply_eq_self, inner_sub_right,
    real_inner_smul_right, sub_nonneg]
  exact dilatedModel_quad_le x

theorem state_dilatedModel_le {ρ : (FreeTreeH →L[ℝ] FreeTreeH) →L[ℝ] ℝ}
    (h1 : ρ 1 = 1) (hpos : ∀ T : FreeTreeH →L[ℝ] FreeTreeH, PosOp T → 0 ≤ ρ T) :
    ρ dilatedModel ≤ (Degree8.z : ℝ) := by
  have h := hpos _ dilatedModel_posOp
  rw [map_sub, map_smul, h1, smul_eq_mul, mul_one, sub_nonneg] at h
  exact h

/-- Operator positivity on `Realization.H Degree8.dilationLaw` directly from
`Realization.model_edges_unconditional`. -/
theorem model_posOp_unconditional :
    PosOp ((Degree8.z : ℝ) •
      (1 : Realization.H Degree8.dilationLaw →L[ℝ] Realization.H Degree8.dilationLaw) -
      Realization.model Degree8.dilationLaw) := by
  intro x
  simp only [sub_apply, smul_apply, one_apply_eq_self, inner_sub_right,
    real_inner_smul_right, sub_nonneg]
  by_cases hx : x = 0
  · simp [hx]
  · have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let u : Realization.H Degree8.dilationLaw := ‖x‖⁻¹ • x
    have hu : ⟪u, u⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne', one_pow]
    have hle : ⟪u, Realization.model Degree8.dilationLaw u⟫ ≤ (Degree8.z : ℝ) :=
      ((Realization.edge_isLUB Degree8.dilationLaw).1 ⟨u, hu, rfl⟩).trans
        Realization.model_edges_unconditional.1
    have hscale : ⟪x, Realization.model Degree8.dilationLaw x⟫ =
        ‖x‖ ^ 2 * ⟪u, Realization.model Degree8.dilationLaw u⟫ := by
      simp only [u, map_smul, real_inner_smul_left, real_inner_smul_right]
      rw [show ‖x‖ ^ 2 * (‖x‖⁻¹ * (‖x‖⁻¹ * ⟪x, Realization.model Degree8.dilationLaw x⟫)) =
          (‖x‖ * ‖x‖⁻¹) ^ 2 * ⟪x, Realization.model Degree8.dilationLaw x⟫ by ring,
        mul_inv_cancel₀ hn.ne', one_pow, one_mul]
    rw [hscale, real_inner_self_eq_norm_sq, mul_comm]
    exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)

/-- The Row 7 (`c = 0.66605`) forcing lower-bound value from `Degree8.dilation_forcing_margin`. -/
def row7ForcingValue : ℝ :=
  (3 / 4 + 2 * ((Degree8.eta : ℝ) / Degree8.scale)) * (66605 / 100000 : ℝ) ^ 2 +
    ((Degree8.lam : ℝ) + (Degree8.gam : ℝ) / Degree8.scale) * (66605 / 100000 : ℝ)

theorem row7ForcingValue_gt_z : (Degree8.z : ℝ) < row7ForcingValue := by
  have hm := Degree8.dilation_forcing_margin
  unfold row7ForcingValue
  linarith

/-- Direct Row 7 contradiction for any unital positive state on
`Realization.H Degree8.dilationLaw`, invoking `Realization.model_edges_unconditional`
and `Degree8.dilation_forcing_margin`. -/
theorem row7_contradiction_of_dilationLaw_state
    {ρ : (Realization.H Degree8.dilationLaw →L[ℝ] Realization.H Degree8.dilationLaw) →L[ℝ] ℝ}
    (h1 : ρ 1 = 1)
    (hpos : ∀ T : Realization.H Degree8.dilationLaw →L[ℝ] Realization.H Degree8.dilationLaw,
      PosOp T → 0 ≤ ρ T)
    (hforce : row7ForcingValue ≤ ρ (Realization.model Degree8.dilationLaw)) : False := by
  have hle : ρ (Realization.model Degree8.dilationLaw) ≤ (Degree8.z : ℝ) := by
    have h := hpos _ model_posOp_unconditional
    rw [map_sub, map_smul, h1, smul_eq_mul, mul_one, sub_nonneg] at h
    exact h
  linarith [row7ForcingValue_gt_z]

/-- End-to-end Row 7 (`0.66605`) contradiction from finite-dimensional matrix frames satisfying
the stage-`m` moment bounds on `FreeTreeH` and an asymptotic forcing lower bound matching
`Degree8.dilation_forcing_margin`. -/
theorem row7_contradiction_of_stage_momentBounds
    {l : Filter ℕ} (hl : l ≤ atTop) {p : ℕ → ℕ} (hp : Tendsto p atTop l)
    (D : ℕ → MatrixFrames (NCPoly 4))
    (hmom : ∀ m, (D m).MomentBounds l (unitPoly 4)
      (evalPoly treeGenerators (stageMultiplier m)))
    (hforce : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ m in atTop, ∀ᶠ q in l, row7ForcingValue - ε ≤ (D m).sample q modelPoly) :
    False := by
  obtain ⟨σ, τ, val, ρ, hσ, hτ, hρ1, _, hρpos, hinner, houter⟩ :=
    scaledStage_freeProd_exists_iterated_limit_state D hmom hl hp
  have hupper : ρ (evalPoly treeGenerators dilationMultiplier modelPoly) ≤ (Degree8.z : ℝ) := by
    rw [evalPoly_modelPoly_dilated]
    exact state_dilatedModel_le hρ1 hρpos
  have hlower : row7ForcingValue ≤ ρ (evalPoly treeGenerators dilationMultiplier modelPoly) := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hev : ∀ᶠ j in atTop, row7ForcingValue - ε ≤ val (τ j) modelPoly := by
      filter_upwards [hτ.tendsto_atTop.eventually (hforce ε hε)] with j hj
      have hseq : ∀ᶠ k in atTop,
          row7ForcingValue - ε ≤ (D (τ j)).sample (p (σ (τ j) k)) modelPoly :=
        (hp.comp (hσ (τ j)).tendsto_atTop).eventually hj
      exact ge_of_tendsto (hinner (τ j) modelPoly) hseq
    have hlim : row7ForcingValue - ε ≤
        ρ (evalPoly treeGenerators dilationMultiplier modelPoly) :=
      ge_of_tendsto (houter modelPoly) hev
    linarith
  linarith [row7ForcingValue_gt_z]

/-- Corollary of `row7_contradiction_of_stage_momentBounds` for a countably generated filter `l`
and an explicit vanishing stage-dependent forcing shift `δ m → 0`. -/
theorem row7_contradiction_of_stage_momentBounds_shift
    {l : Filter ℕ} [l.IsCountablyGenerated] [l.NeBot] (hl : l ≤ atTop)
    (D : ℕ → MatrixFrames (NCPoly 4))
    (hmom : ∀ m, (D m).MomentBounds l (unitPoly 4)
      (evalPoly treeGenerators (stageMultiplier m)))
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (hforce : ∀ m, ∀ᶠ q in l, row7ForcingValue - δ m ≤ (D m).sample q modelPoly) :
    False := by
  obtain ⟨p, hp⟩ := exists_seq_tendsto l
  refine row7_contradiction_of_stage_momentBounds hl hp D hmom fun ε hε => ?_
  filter_upwards [hδ.eventually (gt_mem_nhds hε)] with m hm
  filter_upwards [hforce m] with q hq
  linarith

end Row7Bridge

end Paley.FreeProb.CliqueDilationBridge
