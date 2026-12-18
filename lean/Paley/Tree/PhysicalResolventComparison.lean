/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Tree.FreeProductRealization
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram

/-!
# Physical resolvent comparison and the matrix Schwinger–Dyson map

We work on the real corner Hilbert space, so its identity acts as the corner projection.
Open `MatrixOrder` to read matrix inequalities as Loewner comparisons.

* `DysonData.StrictSupersolution.schwinger_dyson` proves convergence and uniqueness.
 The order interval bounded by the gap and its negative is the unit ball used in
 `deriv_geometric`. Positivity gives contraction there without a change of coordinates.
* `DysonData.lehner_bound` uses the creation-operator compressions directly.
* `physical_fixed_point` takes physical coercivity, subordination and the self-energy
 majorant as inputs. It transfers the deterministic margin to the physical resolvent.
* `Realization.physical_of_tree_gram` accepts a finite two-source variational estimate
 and an identification of deterministic moments between representations.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Tree

open Matrix Filter
open scoped RealInnerProductSpace MatrixOrder Matrix.Norms.Elementwise Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ

/-! ## Quadratic forms and bounded inverses -/

/-- Quadratic-form order. Antisymmetry requires symmetry of the operators. -/
def OpLe (A B : (H →L[ℝ] H)) : Prop := ∀ x, ⟪x, A x⟫ ≤ ⟪x, B x⟫

/-- A specified uniform lower bound. -/
def OpCoercive (A : (H →L[ℝ] H)) (c : ℝ) : Prop := ∀ x, c * ⟪x, x⟫ ≤ ⟪x, A x⟫

variable {A B R T : (H →L[ℝ] H)} {c : ℝ}

theorem OpCoercive.mono (h : OpCoercive A c) (hab : OpLe A B) : OpCoercive B c :=
  fun x => (h x).trans (hab x)

theorem OpCoercive.posOp (h : OpCoercive A c) (hc : 0 ≤ c) : PosOp A :=
  fun x => (mul_nonneg hc real_inner_self_nonneg).trans (h x)

/-- Lax–Milgram supplies both inverse identities, even without symmetry. -/
theorem OpCoercive.isUnit [CompleteSpace H] (h : OpCoercive A c) (hc : 0 < c) :
    IsUnit A := by
  have hb : IsCoercive ((innerSL ℝ).comp A) := by
    refine ⟨c, hc, fun x => ?_⟩
    change _ ≤ ⟪A x, x⟫
    rw [real_inner_comm, mul_assoc, ← sq, ← real_inner_self_eq_norm_sq]
    exact h x
  let e := hb.continuousLinearEquivOfBilin
  have he (x : H) : A x = e x :=
    hb.unique_continuousLinearEquivOfBilin (v := x) (f := A x) (fun _ => rfl)
  refine isUnit_iff_exists.mpr ⟨e.symm.toContinuousLinearMap, ?_, ?_⟩
  · ext x
    change A (e.symm x) = x
    rw [he, e.apply_symm_apply]
  · ext x
    change e.symm (A x) = x
    rw [he, e.symm_apply_apply]

theorem op_inverse_apply (ha : IsUnit A) (x : H) : A (Ring.inverse A x) = x := by
  change (A * Ring.inverse A) x = x
  rw [Ring.mul_inverse_cancel _ ha]
  rfl

theorem op_inverse_symm (hs : SymOp A) (hr : ∀ x, A (R x) = x) : SymOp R := by
  intro x y
  simpa only [hr] using (hs (R x) (R y)).symm

theorem op_inverse_pos (hp : PosOp A) (hr : ∀ x, A (R x) = x) : PosOp R := by
  intro x
  simpa only [hr, real_inner_comm x (R x)] using hp (R x)

theorem op_resolvent_identity (ha : R * A = 1) (hb : B * T = 1) :
    R - T = R * (B - A) * T := by
  rw [mul_sub, sub_mul, ha, mul_assoc, hb, mul_one, one_mul]

/-- Variational lower bound, with equality at the inverse applied to the source. -/
theorem op_inverse_square (hs : SymOp A) (hp : PosOp A) (hr : ∀ x, A (R x) = x)
    (x y : H) : 2 * ⟪x, y⟫ - ⟪y, A y⟫ ≤ ⟪x, R x⟫ := by
  have h := hp (y - R x)
  rw [map_sub, hr, inner_sub_left, inner_sub_right, inner_sub_right,
    ← hs (R x) y, hr, real_inner_comm x y, real_inner_comm x (R x)] at h
  linarith only [h]

theorem op_inverse_antitone (hs : SymOp A) (hp : PosOp A) (hr : ∀ x, A (R x) = x)
    (ht : ∀ x, B (T x) = x) (hab : OpLe A B) : OpLe T R := by
  intro x
  have h := hab (T x)
  rw [ht, real_inner_comm x (T x)] at h
  linarith only [op_inverse_square hs hp hr x (T x), h]

theorem op_inverse_convex {t : ℝ} {U : (H →L[ℝ] H)} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (ha : SymOp A) (pa : PosOp A) (hr : ∀ x, A (R x) = x)
    (hb : SymOp B) (pb : PosOp B) (hs : ∀ x, B (T x) = x)
    (hu : ∀ x, ((1 - t) • A + t • B) (U x) = x) :
    OpLe U ((1 - t) • R + t • T) := by
  intro x
  have h := congrArg (inner ℝ (U x)) (hu x)
  simp only [_root_.add_apply, _root_.smul_apply, inner_add_right,
    real_inner_smul_right, real_inner_comm x (U x)] at h ⊢
  linarith only [h, mul_le_mul_of_nonneg_left (op_inverse_square ha pa hr x (U x))
    (sub_nonneg.mpr ht'), mul_le_mul_of_nonneg_left (op_inverse_square hb pb hs x (U x)) ht]

theorem op_inverse_minorant (ha : SymOp A) (hr : ∀ x, A (R x) = x)
    (hb : SymOp B) (pb : PosOp B) (hs : ∀ x, B (T x) = x) :
    OpLe (R + R * (A - B) * R) T := by
  intro x
  change ⟪x, R x + R ((A - B) (R x))⟫ ≤ _
  rw [inner_add_right, ← op_inverse_symm ha hr x ((A - B) (R x)), _root_.sub_apply, hr,
    inner_sub_right, real_inner_comm x (R x)]
  linarith only [op_inverse_square hb pb hs x (R x)]

/-! ## The covariance and source maps -/

variable {D D₀ : H →L[ℝ] H} {M N S X : Mat} {z z₀ ε : ℝ}

/-- The covariance uses the sum of the off-diagonal entries on the full matrix space. -/
def sigmaOp (D : H →L[ℝ] H) : Mat →L[ℝ] (H →L[ℝ] H) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => M 1 1 • 1 + (M 0 1 + M 1 0) • D + M 0 0 • (D * D)
      map_add' := by
        intro M N
        simp only [Matrix.add_apply, add_smul]
        abel
      map_smul' := by
        intro a M
        simp only [Matrix.smul_apply, smul_add, smul_eq_mul, ← mul_add, mul_smul,
          RingHom.id_apply] }

theorem sigmaOp_apply (D : H →L[ℝ] H) (M : Mat) :
    sigmaOp D M = M 1 1 • 1 + (M 0 1 + M 1 0) • D + M 0 0 • (D * D) := rfl

theorem sigmaOp_of_isHermitian (D : H →L[ℝ] H) (hm : M.IsHermitian) :
    sigmaOp D M = M 1 1 • 1 + (2 * M 0 1) • D + M 0 0 • (D * D) := by
  rw [sigmaOp_apply, show M 1 0 = M 0 1 from hm.apply 0 1, two_mul]

theorem sigmaOp_symm (hd : SymOp D) (M : Mat) : SymOp (sigmaOp D M) := by
  intro x y
  simp only [sigmaOp_apply, _root_.add_apply, _root_.smul_apply, one_apply_eq_self,
    mul_apply_eq_comp, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, hd _ _]

theorem sigmaOp_mono (hd : SymOp D) (hm : M ≤ N) : OpLe (sigmaOp D M) (sigmaOp D N) := by
  intro x
  have he (Y : Mat) :
      ⟪x, sigmaOp D Y x⟫ =
        ⟪(WithLp.toLp 2 ![D x, x] : Column 2 H),
          matrixLift Y (WithLp.toLp 2 ![D x, x])⟫ := by
    simp [sigmaOp_apply, PiLp.inner_apply, matrixLift, Fin.sum_univ_two, inner_add_right,
      real_inner_smul_right, hd _ _,
      show ⟪x, D (D x)⟫ = ‖D x‖ ^ 2 by rw [← hd, real_inner_self_eq_norm_sq]]
    ring
  rw [he, he]
  exact matrixLift_le (Matrix.le_iff.mp hm) _

/-- The physical precision in the corner. -/
def precision (D₀ D : H →L[ℝ] H) (z : ℝ) (M : Mat) :=
  z • (1 : H →L[ℝ] H) - D₀ - sigmaOp D M

theorem precision_eq_matrixPrecision (D₀ D : H →L[ℝ] H) (z : ℝ) (M : Mat) :
    ⇑(precision D₀ D z M) = matrixPrecision z D₀ D M := by
  funext x
  simp [precision, sigmaOp_apply, matrixPrecision, sourceRow, sourceCol, matrixLift,
    swapPair, vecMul, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, add_smul]
  abel

theorem precision_symm (h₀ : SymOp D₀) (hd : SymOp D) (z : ℝ) (M : Mat) :
    SymOp (precision D₀ D z M) := by
  intro x y
  simp only [precision, _root_.sub_apply, _root_.smul_apply, one_apply_eq_self,
    inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, h₀ _ _,
    sigmaOp_symm hd M _ _]

theorem precision_order (D₀ : H →L[ℝ] H) (hd : SymOp D) (hz : z₀ ≤ z) (hm : M ≤ N) :
    OpLe (precision D₀ D z₀ N) (precision D₀ D z M) := by
  intro x
  simp only [precision, _root_.sub_apply, _root_.smul_apply, one_apply_eq_self,
    inner_sub_right, real_inner_smul_right]
  exact sub_le_sub (sub_le_sub (mul_le_mul_of_nonneg_right hz
    real_inner_self_nonneg) le_rfl) (sigmaOp_mono hd hm x)

/-- A continuous positive functional. Normalization and traciality are unnecessary. -/
def PositiveState (τ : (H →L[ℝ] H) →L[ℝ] ℝ) : Prop := ∀ A : H →L[ℝ] H, PosOp A → 0 ≤ τ A

variable {τ : (H →L[ℝ] H) →L[ℝ] ℝ}

theorem PositiveState.mono (hτ : PositiveState τ) (hab : OpLe A B) : τ A ≤ τ B := by
  rw [← sub_nonneg, ← map_sub]
  apply hτ
  intro x
  rw [_root_.sub_apply, inner_sub_right]
  exact sub_nonneg.mpr (hab x)

/-- The two source letters. -/
def sourceLetter (D : H →L[ℝ] H) (i : Fin 2) : H →L[ℝ] H := ![1, D] i

theorem sourceLetter_symm (hd : SymOp D) (i : Fin 2) : SymOp (sourceLetter D i) := by
  fin_cases i
  · exact fun _ _ => rfl
  · exact hd

/-- Matrix of moments of the resolvent, linear in its operator argument. -/
def matrixTrace (τ : (H →L[ℝ] H) →L[ℝ] ℝ) (D : H →L[ℝ] H) :
    (H →L[ℝ] H) →L[ℝ] Mat where
  toFun R := Matrix.of fun i j => τ (sourceLetter D i * R * sourceLetter D j)
  map_add' := by
    intro U V
    ext i j
    simp [mul_add, add_mul]
  map_smul' := by
    intro a U
    ext i j
    simp
  cont := by
    apply continuous_matrix
    intro i j
    exact τ.continuous.comp ((continuous_const.mul continuous_id).mul continuous_const)

theorem matrixTrace_apply (τ : (H →L[ℝ] H) →L[ℝ] ℝ) (D R : H →L[ℝ] H) (i j : Fin 2) :
    matrixTrace τ D R i j = τ (sourceLetter D i * R * sourceLetter D j) := rfl

theorem matrixTrace_entries (τ : (H →L[ℝ] H) →L[ℝ] ℝ) (D R : H →L[ℝ] H) :
    matrixTrace τ D R = !![τ R, τ (R * D); τ (D * R), τ (D * R * D)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrixTrace_apply, sourceLetter]

theorem matrixTrace_symm (hτ : PositiveState τ) (hd : SymOp D) (hr : SymOp R) :
    (matrixTrace τ D R).IsHermitian := by
  have h (i j : Fin 2) : OpLe (sourceLetter D i * R * sourceLetter D j)
      (sourceLetter D j * R * sourceLetter D i) := by
    intro x
    simp only [mul_apply_eq_comp, ← sourceLetter_symm hd _ x]
    rw [← hr, real_inner_comm]
  ext i j
  exact le_antisymm (hτ.mono (h j i)) (hτ.mono (h i j))

theorem matrixTrace_pos (hτ : PositiveState τ) (hd : SymOp D) (hr : SymOp R)
    (hp : PosOp R) : 0 ≤ matrixTrace τ D R := by
  refine Matrix.nonneg_iff_posSemidef.mpr (posSemidef_iff_dotProduct_mulVec.mpr
    ⟨matrixTrace_symm hτ hd hr, fun v => ?_⟩)
  let F := v 0 • (1 : H →L[ℝ] H) + v 1 • D
  have hf : SymOp F := by
    intro x y
    simp [F, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hd _ _]
  have h := hτ (F * R * F) (fun x => by
    change 0 ≤ ⟪x, F (R (F x))⟫
    rw [← hf]
    exact hp _)
  simp [F, mul_add, add_mul] at h
  simp [dotProduct, mulVec, Fin.sum_univ_two, matrixTrace_apply, sourceLetter]
  linarith only [h]

theorem matrixTrace_mono (hτ : PositiveState τ) (hd : SymOp D) (ha : SymOp A)
    (hb : SymOp B) (hab : OpLe A B) : matrixTrace τ D A ≤ matrixTrace τ D B := by
  rw [← sub_nonneg, ← map_sub]
  apply matrixTrace_pos hτ hd
  · intro x y
    simp [_root_.sub_apply, inner_sub_left, inner_sub_right, ha _ _, hb _ _]
  · intro x
    rw [_root_.sub_apply, inner_sub_right]
    exact sub_nonneg.mpr (hab x)

/-! ## Scalar quadratic forms determine convergence in matrix order -/

namespace Dyson

private def quad (v : Fin 2 → ℝ) (M : Mat) := star v ⬝ᵥ M *ᵥ v

private theorem quad_mono (v : Fin 2 → ℝ) (h : M ≤ N) : quad v M ≤ quad v N := by
  have hq := (Matrix.le_iff.mp h).dotProduct_mulVec_nonneg v
  rwa [sub_mulVec, dotProduct_sub, sub_nonneg] at hq

private theorem quad_cont (v : Fin 2 → ℝ) : Continuous (quad v) := by
  unfold quad
  fun_prop

private theorem entry_eq (h : M.IsHermitian) (i j : Fin 2) :
    M i j = (quad (Pi.single i 1 + Pi.single j 1) M -
      quad (Pi.single i 1) M - quad (Pi.single j 1) M) / 2 := by
  have he : M j i = M i j := h.apply i j
  simp [quad, add_dotProduct, dotProduct_add, mulVec_add, he]
  ring

private theorem tendsto_entries {f : ℕ → Mat} (hf : ∀ n, (f n).IsHermitian)
    {q : (Fin 2 → ℝ) → ℝ}
    (hq : ∀ v, Tendsto (fun n => quad v (f n)) atTop (𝓝 (q v))) :
    Tendsto f atTop (𝓝 (Matrix.of fun i j =>
      (q (Pi.single i 1 + Pi.single j 1) - q (Pi.single i 1) - q (Pi.single j 1)) / 2)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  simp_rw [entry_eq (hf _) i j]
  exact (((hq _).sub (hq _)).sub (hq _)).div_const 2

/-- Loewner monotone convergence in finite dimension, by polarization. -/
theorem tendsto_of_monotone {f : ℕ → Mat} (hf : Monotone f)
    (hb : ∀ n, f n ∈ Set.Icc 0 S) : ∃ M, Tendsto f atTop (𝓝 M) := by
  have hq (v : Fin 2 → ℝ) : Monotone (fun n => quad v (f n)) :=
    fun _ _ h => quad_mono v (hf h)
  exact ⟨_, tendsto_entries (fun n => (hb n).1.posSemidef.isHermitian)
    (fun v => tendsto_atTop_ciSup (hq v)
      ⟨quad v S, by rintro _ ⟨n, rfl⟩; exact quad_mono v (hb n).2⟩)⟩

theorem tendsto_zero_of_order_bounds {f g : ℕ → Mat} (hf : ∀ n, f n ≤ g n)
    (hl : ∀ n, -g n ≤ f n) (hs : ∀ n, (f n).IsHermitian)
    (hg : Tendsto g atTop (𝓝 0)) : Tendsto f atTop (𝓝 0) := by
  have hq (v : Fin 2 → ℝ) : Tendsto (fun n => quad v (f n)) atTop (𝓝 0) := by
    have hu := ((quad_cont v).tendsto _).comp hg
    have hd := ((quad_cont v).tendsto _).comp hg.neg
    simp only [neg_zero, show quad v 0 = 0 by simp [quad]] at hu hd
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hd hu
      (fun n => quad_mono v (hl n)) (fun n => quad_mono v (hf n))
  simpa [show (Matrix.of fun _ _ => (0 : ℝ)) = (0 : Mat) from rfl] using
    tendsto_entries hs (q := fun _ => 0) hq

/-- Largest eigenvalue, using the actual spectrum of the symmetric matrix. -/
def topEigen (h : M.IsHermitian) : ℝ := max (h.eigenvalues 0) (h.eigenvalues 1)

theorem le_topEigen (h : M.IsHermitian) : M ≤ topEigen h • (1 : Mat) := by
  let U : Mat := h.eigenvectorUnitary
  have hd : (diagonal (fun i => topEigen h - h.eigenvalues i)).PosSemidef := by
    apply posSemidef_diagonal_iff.mpr
    intro i
    apply sub_nonneg.mpr
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  have he : M = U * diagonal h.eigenvalues * Uᴴ := by
    simpa only [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      RCLike.ofReal_real_eq_id, Function.id_comp] using h.spectral_theorem
  have hu : U * Uᴴ = 1 := h.eigenvectorUnitary.property.2
  have he' : diagonal (fun i => topEigen h - h.eigenvalues i) =
      topEigen h • (1 : Mat) - diagonal h.eigenvalues := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  have hp := hd.mul_mul_conjTranspose_same U
  rw [he', mul_sub, sub_mul, ← he, mul_smul_comm, mul_one, smul_mul_assoc, hu] at hp
  exact Matrix.le_iff.mpr hp

end Dyson

/-! ## The matrix Schwinger–Dyson map -/

/-- Coefficients and state for the bilinear perturbation. -/
structure DysonData (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  D₀ : H →L[ℝ] H
  D₁ : H →L[ℝ] H
  τ : (H →L[ℝ] H) →L[ℝ] ℝ
  symm₀ : SymOp D₀
  symm₁ : SymOp D₁
  positive : PositiveState τ

namespace DysonData

variable (d : DysonData H)

/-- Corner precision at spectral parameter `z`. -/
def prec (z : ℝ) (M : Mat) := precision d.D₀ d.D₁ z M

/-- Resolvent on the coercive domain. -/
def res (z : ℝ) (M : Mat) := Ring.inverse (d.prec z M)

/-- The two by two matrix Schwinger–Dyson map. -/
def Phi (z : ℝ) (M : Mat) := matrixTrace d.τ d.D₁ (d.res z M)

/-- The derivative written as a composition of three positive maps. -/
def derivPhi (z : ℝ) (M : Mat) : Mat →L[ℝ] Mat :=
  (matrixTrace d.τ d.D₁).comp
    ((ContinuousLinearMap.mulLeftRight ℝ _ (d.res z M) (d.res z M)).comp (sigmaOp d.D₁))

theorem derivPhi_apply (z : ℝ) (M X : Mat) :
    d.derivPhi z M X =
      matrixTrace d.τ d.D₁ (d.res z M * sigmaOp d.D₁ X * d.res z M) := rfl

theorem prec_symm (z : ℝ) (M : Mat) : SymOp (d.prec z M) :=
  precision_symm d.symm₀ d.symm₁ z M

/-- The margins are independent of the point in the order interval. -/
structure StrictSupersolution (z₀ : ℝ) (S : Mat) (c ε : ℝ) : Prop where
  pos : S.PosDef
  hc : 0 < c
  he : 0 < ε
  lower : OpCoercive (d.prec z₀ S) c
  upper : d.Phi z₀ S ≤ S - ε • (1 : Mat)

variable {d} [CompleteSpace H]

theorem hasFDerivAt_Phi (hu : IsUnit (d.prec z M)) :
    HasFDerivAt (d.Phi z) (d.derivPhi z M) M := by
  have hi : HasFDerivAt Ring.inverse
      (-ContinuousLinearMap.mulLeftRight ℝ _ (d.res z M) (d.res z M)) (d.prec z M) := by
    unfold res
    simpa only [← Ring.inverse_unit, hu.unit_spec] using
      hasFDerivAt_ringInverse (𝕜 := ℝ) hu.unit
  have hp : HasFDerivAt (d.prec z) (-(sigmaOp d.D₁)) M :=
    (sigmaOp d.D₁).hasFDerivAt.const_sub (z • (1 : H →L[ℝ] H) - d.D₀)
  have h := (matrixTrace d.τ d.D₁).hasFDerivAt.comp M (hi.comp M hp)
  have he : d.derivPhi z M = (matrixTrace d.τ d.D₁).comp
      ((-ContinuousLinearMap.mulLeftRight ℝ _ (d.res z M) (d.res z M)).comp
        (-(sigmaOp d.D₁))) := by
    apply ContinuousLinearMap.ext
    intro X
    simp [derivPhi]
  rw [he]
  exact h

namespace StrictSupersolution

variable (s : d.StrictSupersolution z₀ S c ε) (hz : z₀ ≤ z)
include s hz

omit [CompleteSpace H] in
theorem coercive (hm : M ≤ S) : OpCoercive (d.prec z M) c :=
  s.lower.mono (precision_order d.D₀ d.symm₁ hz hm)

theorem right (hm : M ≤ S) (x : H) : d.prec z M (d.res z M x) = x :=
  op_inverse_apply ((s.coercive hz hm).isUnit s.hc) x

theorem symm_res (hm : M ≤ S) : SymOp (d.res z M) :=
  op_inverse_symm (d.prec_symm _ _) (s.right hz hm)

theorem pos_res (hm : M ≤ S) : PosOp (d.res z M) :=
  op_inverse_pos ((s.coercive hz hm).posOp s.hc.le) (s.right hz hm)

theorem nonneg (hm : M ≤ S) : 0 ≤ d.Phi z M :=
  matrixTrace_pos d.positive d.symm₁ (s.symm_res hz hm) (s.pos_res hz hm)

theorem mono (hmn : M ≤ N) (hn : N ≤ S) : d.Phi z M ≤ d.Phi z N :=
  matrixTrace_mono d.positive d.symm₁ (s.symm_res hz (hmn.trans hn)) (s.symm_res hz hn)
    (op_inverse_antitone (d.prec_symm z N) ((s.coercive hz hn).posOp s.hc.le)
      (s.right hz hn) (s.right hz (hmn.trans hn))
      (precision_order d.D₀ d.symm₁ le_rfl hmn))

theorem antitone {w : ℝ} (hzw : z ≤ w) (hm : M ≤ S) : d.Phi w M ≤ d.Phi z M :=
  matrixTrace_mono d.positive d.symm₁ (s.symm_res (hz.trans hzw) hm) (s.symm_res hz hm)
    (op_inverse_antitone (d.prec_symm z M) ((s.coercive hz hm).posOp s.hc.le)
      (s.right hz hm) (s.right (hz.trans hzw) hm)
      (precision_order d.D₀ d.symm₁ hzw le_rfl))

theorem bound (hm : M ≤ S) : d.Phi z M ≤ S - ε • (1 : Mat) :=
  (s.mono hz hm le_rfl).trans ((s.antitone le_rfl hz le_rfl).trans s.upper)

theorem selfMap (hm : M ≤ S) : d.Phi z M ≤ S :=
  (s.bound hz hm).trans (sub_le_self _ (smul_nonneg s.he.le zero_le_one))

theorem convex {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (hm : M ≤ S) (hn : N ≤ S) :
    d.Phi z ((1 - t) • M + t • N) ≤ (1 - t) • d.Phi z M + t • d.Phi z N := by
  have hb := add_le_add (smul_le_smul_of_nonneg_left hm (sub_nonneg.mpr ht'))
    (smul_le_smul_of_nonneg_left hn ht)
  rw [← add_smul, sub_add_cancel, one_smul] at hb
  have he : (1 - t) • d.prec z M + t • d.prec z N =
      d.prec z ((1 - t) • M + t • N) := by
    simp only [prec, precision, map_add, map_smul]
    simp only [smul_sub, sub_smul, one_smul]
    abel
  unfold Phi
  rw [← map_smul, ← map_smul, ← map_add]
  apply matrixTrace_mono d.positive d.symm₁ (s.symm_res hz hb)
  · intro x y
    simp only [_root_.add_apply, _root_.smul_apply, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, s.symm_res hz hm _ _, s.symm_res hz hn _ _]
  · apply op_inverse_convex ht ht' (d.prec_symm _ _) ((s.coercive hz hm).posOp s.hc.le)
      (s.right hz hm) (d.prec_symm _ _) ((s.coercive hz hn).posOp s.hc.le) (s.right hz hn)
    rw [he]
    exact s.right hz hb

theorem differentiable (hm : M ≤ S) : HasFDerivAt (d.Phi z) (d.derivPhi z M) M :=
  hasFDerivAt_Phi ((s.coercive hz hm).isUnit s.hc)

theorem deriv_symm (hm : M ≤ S) (X : Mat) : (d.derivPhi z M X).IsHermitian := by
  rw [derivPhi_apply]
  apply matrixTrace_symm d.positive d.symm₁
  intro x y
  simp only [mul_apply_eq_comp, s.symm_res hz hm _ _, sigmaOp_symm d.symm₁ X _ _]

theorem deriv_pos (hm : M ≤ S) (hx : 0 ≤ X) : 0 ≤ d.derivPhi z M X := by
  rw [derivPhi_apply]
  apply matrixTrace_pos d.positive d.symm₁
  · intro x y
    simp only [mul_apply_eq_comp, s.symm_res hz hm _ _, sigmaOp_symm d.symm₁ X _ _]
  intro x
  simp only [mul_apply_eq_comp, ← s.symm_res hz hm x]
  simpa using sigmaOp_mono d.symm₁ hx (d.res z M x)

theorem tangent (hm : M ≤ S) (hn : N ≤ S) :
    d.derivPhi z M (N - M) ≤ d.Phi z N - d.Phi z M := by
  have he : sigmaOp d.D₁ (N - M) = d.prec z M - d.prec z N := by
    rw [map_sub]
    unfold prec precision
    abel
  rw [le_sub_iff_add_le', derivPhi_apply, he]
  unfold Phi
  rw [← map_add]
  apply matrixTrace_mono d.positive d.symm₁ _ (s.symm_res hz hn)
  · exact op_inverse_minorant (d.prec_symm _ _) (s.right hz hm) (d.prec_symm _ _)
      ((s.coercive hz hn).posOp s.hc.le) (s.right hz hn)
  · intro x y
    simp only [_root_.add_apply, _root_.sub_apply, mul_apply_eq_comp, inner_add_left,
      inner_add_right, inner_sub_left, inner_sub_right, s.symm_res hz hm _ _,
      d.prec_symm _ _ _ _, map_sub]

end StrictSupersolution
end DysonData

/-! ## Contraction in the order-unit norm -/

namespace Dyson

variable {L : Mat →L[ℝ] Mat} {E : Mat} {q r : ℝ}

/-- The closed ball of radius `r` for the order unit `E`. -/
def inBall (E : Mat) (r : ℝ) (X : Mat) : Prop := - (r • E) ≤ X ∧ X ≤ r • E

theorem exists_radius (he : 0 < ε) (hb : ε • (1 : Mat) ≤ E) (hx : X.IsHermitian) :
    ∃ r : ℝ, 0 ≤ r ∧ inBall E r X := by
  let a := max 0 (max (topEigen hx) (topEigen hx.neg))
  have ha : 0 ≤ a := le_max_left _ _
  have h : a • (1 : Mat) ≤ (a / ε) • E := by
    have h := smul_le_smul_of_nonneg_left hb (div_nonneg ha he.le)
    rwa [smul_smul, div_mul_cancel₀ _ he.ne'] at h
  refine ⟨a / ε, div_nonneg ha he.le, ?_, ?_⟩
  · rw [neg_le]
    exact (le_topEigen hx.neg).trans ((smul_le_smul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) zero_le_one).trans h)
  · exact (le_topEigen hx).trans ((smul_le_smul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) zero_le_one).trans h)

theorem contract (hl : Monotone L) (hle : L E ≤ q • E) (hr : 0 ≤ r)
    (hx : inBall E r X) : inBall E (r * q) (L X) := by
  have hu : L (r • E) ≤ (r * q) • E := by
    rw [map_smul, mul_smul]
    exact smul_le_smul_of_nonneg_left hle hr
  refine ⟨(neg_le_neg hu).trans ?_, (hl hx.2).trans hu⟩
  rw [← map_neg]
  exact hl hx.1

theorem geometric (hl : Monotone L) (hle : L E ≤ q • E) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hx : inBall E r X) (k : ℕ) : inBall E (r * q ^ k) (L^[k] X) := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ, ← mul_assoc]
    exact contract hl hle (mul_nonneg hr (pow_nonneg hq _)) ih

theorem decay (hl : Monotone L) (hs : ∀ Y, (L Y).IsHermitian)
    (hle : L E ≤ q • E) (hq : 0 ≤ q) (hq' : q < 1)
    (he : 0 < ε) (hb : ε • (1 : Mat) ≤ E) (hx : X.IsHermitian) :
    Tendsto (fun k => L^[k] X) atTop (𝓝 0) := by
  obtain ⟨r, hr, h⟩ := exists_radius he hb hx
  have hg := geometric hl hle hq hr h
  refine tendsto_zero_of_order_bounds (g := fun k => (r * q ^ k) • E)
    (fun k => (hg k).2) (fun k => (hg k).1) ?_ ?_
  · intro k
    cases k with
    | zero => exact hx
    | succ n =>
      rw [Function.iterate_succ_apply']
      exact hs _
  · simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hq hq').const_mul r).smul
      (tendsto_const_nhds (x := E))

end Dyson

namespace DysonData.StrictSupersolution

variable [CompleteSpace H] {d : DysonData H}
variable (s : d.StrictSupersolution z₀ S c ε) (hz : z₀ ≤ z)
include s hz

theorem deriv_mono (hm : M ≤ S) : Monotone (d.derivPhi z M) := by
  intro X Y h
  rw [← sub_nonneg, ← map_sub]
  exact s.deriv_pos hz hm (sub_nonneg.mpr h)

theorem gap (hm : M ≤ S) (hf : d.Phi z M = M) : ε • (1 : Mat) ≤ S - M := by
  have h := s.bound hz hm
  rw [hf] at h
  exact le_sub_comm.mp h

theorem contraction (hm : M ∈ Set.Icc 0 S) (hf : d.Phi z M = M) :
    let q := 1 - ε / Dyson.topEigen s.pos.isHermitian
    0 ≤ q ∧ q < 1 ∧ d.derivPhi z M (S - M) ≤ q • (S - M) := by
  let a := Dyson.topEigen s.pos.isHermitian
  have hu : S - M ≤ a • (1 : Mat) :=
    (sub_le_self S hm.1).trans (Dyson.le_topEigen s.pos.isHermitian)
  have hea : ε ≤ a := by
    have h := (Matrix.le_iff.mp ((s.gap hz hm.2 hf).trans hu)).diag_nonneg (i := 0)
    simpa using h
  have ha := s.he.trans_le hea
  refine ⟨sub_nonneg.mpr ((div_le_one ha).mpr hea),
    sub_lt_self _ (div_pos s.he ha), ?_⟩
  have hb := smul_le_smul_of_nonneg_left hu (div_pos s.he ha).le
  rw [smul_smul, div_mul_cancel₀ _ ha.ne'] at hb
  refine (s.tangent hz hm.2 le_rfl).trans ?_
  rw [hf, sub_smul, one_smul]
  apply (sub_le_sub (s.bound hz le_rfl) le_rfl).trans
  rw [sub_right_comm]
  exact sub_le_sub le_rfl hb

theorem deriv_tendsto (hm : M ∈ Set.Icc 0 S) (hf : d.Phi z M = M)
    (hx : X.IsHermitian) : Tendsto (fun k => (d.derivPhi z M)^[k] X) atTop (𝓝 0) := by
  obtain ⟨hq, hq', hle⟩ := s.contraction hz hm hf
  exact Dyson.decay (s.deriv_mono hz hm.2) (s.deriv_symm hz hm.2) hle hq hq' s.he
    (s.gap hz hm.2 hf) hx

/-- The order-unit estimate for every iterate, with the largest-eigenvalue constant. -/
theorem deriv_geometric (hm : M ∈ Set.Icc 0 S) (hf : d.Phi z M = M)
    {r : ℝ} (hr : 0 ≤ r) (hx : Dyson.inBall (S - M) r X) (k : ℕ) :
    Dyson.inBall (S - M) (r * (1 - ε / Dyson.topEigen s.pos.isHermitian) ^ k)
      ((d.derivPhi z M)^[k] X) := by
  obtain ⟨hq, _, hle⟩ := s.contraction hz hm hf
  exact Dyson.geometric (s.deriv_mono hz hm.2) hle hq hr hx k

/-- Invertibility on the whole matrix space for the symmetric extension of the covariance. -/
theorem isUnit_one_sub_deriv (hm : M ∈ Set.Icc 0 S) (hf : d.Phi z M = M) :
    IsUnit (1 - (d.derivPhi z M).toLinearMap : Module.End ℝ Mat) := by
  rw [LinearMap.isUnit_iff_ker_eq_bot, LinearMap.ker_eq_bot']
  intro X h
  change X - d.derivPhi z M X = 0 at h
  have he := (sub_eq_zero.mp h).symm
  have hx : X.IsHermitian := he ▸ s.deriv_symm hz hm.2 X
  have ht := s.deriv_tendsto hz hm hf hx
  simp only [Function.iterate_fixed he] at ht
  exact tendsto_nhds_unique tendsto_const_nhds ht

/-- The symmetric equation has a unique symmetric solution for each symmetric right side. -/
theorem solve_linearized (hm : M ∈ Set.Icc 0 S) (hf : d.Phi z M = M)
    (hx : X.IsHermitian) : ∃! Y : Mat, Y.IsHermitian ∧ Y - d.derivPhi z M Y = X := by
  let F : Module.End ℝ Mat := 1 - (d.derivPhi z M).toLinearMap
  have hu : IsUnit F := s.isUnit_one_sub_deriv hz hm hf
  have hi := LinearMap.ker_eq_bot.mp ((LinearMap.isUnit_iff_ker_eq_bot F).mp hu)
  obtain ⟨Y, hy⟩ := LinearMap.injective_iff_surjective.mp hi X
  refine ⟨Y, ⟨?_, hy⟩, fun Z h => hi (h.2.trans hy.symm)⟩
  have he : Y = X + d.derivPhi z M Y := sub_eq_iff_eq_add.mp hy
  exact he.symm ▸ hx.add (s.deriv_symm hz hm.2 Y)

/-- The tangent inequality at a fixed point puts it below every other fixed point. -/
theorem fixed_le (hm : M ∈ Set.Icc 0 S) (hn : N ∈ Set.Icc 0 S)
    (hf : d.Phi z M = M) (hg : d.Phi z N = N) : M ≤ N := by
  have ht := s.tangent hz hm.2 hn.2
  rw [hg, hf, ← neg_sub M N, map_neg, neg_le_neg_iff] at ht
  have hb (k : ℕ) : M - N ≤ (d.derivPhi z M)^[k] (M - N) := by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ht.trans (s.deriv_mono hz hm.2 ih)
  have hlim := s.deriv_tendsto hz hm hf
    (hm.1.posSemidef.isHermitian.sub hn.1.posSemidef.isHermitian)
  exact sub_nonpos.mp (ge_of_tendsto hlim (Eventually.of_forall hb))

theorem picard_bounds (k : ℕ) :
    (d.Phi z)^[k] 0 ∈ Set.Icc 0 (S - ε • (1 : Mat)) := by
  have hs : S - ε • (1 : Mat) ≤ S := sub_le_self _ (smul_nonneg s.he.le zero_le_one)
  induction k with
  | zero => exact ⟨le_rfl, (s.nonneg hz le_rfl).trans (s.bound hz le_rfl)⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨s.nonneg hz (ih.2.trans hs), s.bound hz (ih.2.trans hs)⟩

theorem picard_mono : Monotone (fun k : ℕ => (d.Phi z)^[k] 0) := by
  apply monotone_nat_of_le_succ
  intro k
  induction k with
  | zero => exact (s.picard_bounds hz 1).1
  | succ k ih =>
    simp only [Function.iterate_succ_apply'] at *
    apply s.mono hz ih
    have h := (s.picard_bounds hz (k + 1)).2
    rw [Function.iterate_succ_apply'] at h
    exact h.trans (sub_le_self _ (smul_nonneg s.he.le zero_le_one))

/-- The monotone Picard sequence tends to the unique fixed point on the entire interval. -/
theorem schwinger_dyson :
    ∃ M ∈ Set.Icc 0 (S - ε • (1 : Mat)), d.Phi z M = M ∧
      Tendsto (fun k : ℕ => (d.Phi z)^[k] 0) atTop (𝓝 M) ∧
      ∀ N ∈ Set.Icc 0 S, d.Phi z N = N → N = M := by
  obtain ⟨M, ht⟩ := Dyson.tendsto_of_monotone (s.picard_mono hz) (s.picard_bounds hz)
  have hm := isClosed_Icc.mem_of_tendsto ht (Eventually.of_forall (s.picard_bounds hz))
  have hb : M ∈ Set.Icc 0 S :=
    ⟨hm.1, hm.2.trans (sub_le_self _ (smul_nonneg s.he.le zero_le_one))⟩
  have hf : d.Phi z M = M := by
    have h := ht.comp (tendsto_add_atTop_nat 1)
    simp only [Function.comp_def, Function.iterate_succ_apply'] at h
    exact tendsto_nhds_unique ((s.differentiable hz hb.2).continuousAt.tendsto.comp ht) h
  exact ⟨M, hm, hf, ht, fun N hn hg =>
    le_antisymm (s.fixed_le hz hn hb hg hf) (s.fixed_le hz hb hn hf hg)⟩

theorem unique_fixed_point : ∃! M ∈ Set.Icc 0 S, d.Phi z M = M := by
  obtain ⟨M, hm, hf, _, hu⟩ := s.schwinger_dyson hz
  exact ⟨M, ⟨⟨hm.1, hm.2.trans (sub_le_self _ (smul_nonneg s.he.le zero_le_one))⟩, hf⟩,
    fun N h => hu N h.1 h.2⟩

end DysonData.StrictSupersolution

/-! ## The Lehner bound on a Fock representation -/

namespace DysonData

variable {d : DysonData H} {V L : H →L[ℝ] H}

/-- Only four creation-operator compressions are needed, at a single resolvent. -/
def FockCompression (d : DysonData H) (L R : H →L[ℝ] H) : Prop :=
  ∀ (i j : Fin 2) (x y : H),
    ⟪L x, (sourceLetter d.D₁ i * R * sourceLetter d.D₁ j) (L y)⟫ =
      matrixTrace d.τ d.D₁ R i j * ⟪x, y⟫

theorem FockCompression.bilinear (h : d.FockCompression L R) (x : H) :
    let w := L (d.D₁ x) + d.D₁ (L x)
    ⟪w, R w⟫ = ⟪x, sigmaOp d.D₁ (matrixTrace d.τ d.D₁ R) x⟫ := by
  let D := d.D₁
  have h₀ := h 0 0 (D x) (D x)
  have h₁ := h 0 1 (D x) x
  have h₂ := h 1 0 x (D x)
  have h₃ := h 1 1 x x
  simp only [sourceLetter, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_apply_eq_comp, one_apply_eq_self, D, d.symm₁ _ _] at h₀ h₁ h₂ h₃
  dsimp only
  simp only [map_add, inner_add_left, inner_add_right, sigmaOp_apply, _root_.add_apply,
    _root_.smul_apply, mul_apply_eq_comp, one_apply_eq_self, real_inner_smul_right,
    d.symm₁ _ _]
  linarith only [h₀, h₁, h₂, h₃]

/-- The easy half of the Lehner bound. Here `V` is creation plus annihilation.
The non-strict matrix test suffices. -/
theorem lehner_bound (hV : ∀ x y, ⟪x, V y⟫ = ⟪x, L y⟫ + ⟪L x, y⟫)
    (hl : d.FockCompression L (d.res z S)) (hp : PosOp (d.prec z S))
    (hr : ∀ x, d.prec z S (d.res z S x) = x) (hm : d.Phi z S ≤ S) (x : H) :
    ⟪x, (d.D₀ + V * d.D₁ + d.D₁ * V) x⟫ ≤ z * ⟪x, x⟫ := by
  let w := L (d.D₁ x) + d.D₁ (L x)
  have hw : ⟪w, d.res z S w⟫ ≤ ⟪x, sigmaOp d.D₁ S x⟫ :=
    (hl.bilinear x).trans_le (sigmaOp_mono d.symm₁ hm x)
  have h := (op_inverse_square (d.prec_symm z S) hp hr w x).trans hw
  rw [real_inner_comm x w] at h
  simp only [prec, precision, w, _root_.sub_apply, _root_.smul_apply, one_apply_eq_self,
    inner_sub_right, inner_add_right, real_inner_smul_right, ← d.symm₁ x (L x)] at h
  simp only [_root_.add_apply, mul_apply_eq_comp, inner_add_right, ← d.symm₁ x (V x), hV,
    real_inner_comm (d.D₁ x) (L x), real_inner_comm x (L (d.D₁ x))]
  linarith only [h]

theorem StrictSupersolution.rayleigh [CompleteSpace H]
    (s : d.StrictSupersolution z₀ S c ε)
    (hV : ∀ x y, ⟪x, V y⟫ = ⟪x, L y⟫ + ⟪L x, y⟫)
    (hl : d.FockCompression L (d.res z₀ S)) (x : H) :
    ⟪x, (d.D₀ + V * d.D₁ + d.D₁ * V) x⟫ ≤ z₀ * ⟪x, x⟫ :=
  lehner_bound hV hl (s.lower.posOp s.hc.le) (s.right le_rfl le_rfl)
    (s.selfMap le_rfl le_rfl) x

end DysonData

/-! ## Conditional expectation and the self-energy comparison -/

/-- Trace-preserving conditional expectation onto its fixed algebra.
The bimodule identities apply to every deterministic letter. -/
structure DetExpectation (τ : (H →L[ℝ] H) →L[ℝ] ℝ) where
  E : (H →L[ℝ] H) →ₗ[ℝ] (H →L[ℝ] H)
  positive : ∀ X : H →L[ℝ] H, PosOp X → PosOp (E X)
  symm : ∀ X : H →L[ℝ] H, SymOp X → SymOp (E X)
  unital : E 1 = 1
  idem : ∀ X, E (E X) = E X
  left : ∀ D, E D = D → ∀ X, E (D * X) = D * E X
  right : ∀ D, E D = D → ∀ X, E (X * D) = E X * D
  trace : ∀ X, τ (E X) = τ X

/-- The centered random letter `h` and majorant `dₘ` are already compressed to the corner. -/
def comparisonPrecision (A : H →L[ℝ] H) (b : ℝ) (h dₘ : H →L[ℝ] H) :=
  A + (3 / 4 * b) • h - dₘ

variable {C : DetExpectation τ} {dₘ : H →L[ℝ] H}
  {energy : (H →L[ℝ] H) → (H →L[ℝ] H)}

/-- Subordination in right-inverse form. The comparison inverse may be supplied directly
by the tree model. -/
theorem conditional_resolvent_le (ha : SymOp A) (hp : PosOp A) (ht : ∀ x, A (T x) = x)
    (hsub : ∀ x, (A + dₘ - energy (C.E R)) (C.E R x) = x)
    (hmajor : OpLe (energy (C.E R)) dₘ) : OpLe (C.E R) T := by
  apply op_inverse_antitone ha hp ht hsub
  intro x
  rw [_root_.sub_apply, _root_.add_apply, inner_sub_right, inner_add_right]
  linarith only [hmajor x]

private theorem subordination_right [CompleteSpace H] (ha : OpCoercive A c) (hc : 0 < c)
    (hsub : C.E R = Ring.inverse (A + dₘ - energy (C.E R)))
    (hmajor : OpLe (energy (C.E R)) dₘ) :
    ∀ x, (A + dₘ - energy (C.E R)) (C.E R x) = x := by
  have hb : OpLe A (A + dₘ - energy (C.E R)) := by
    intro x
    rw [_root_.sub_apply, _root_.add_apply, inner_sub_right, inner_add_right]
    linarith only [hmajor x]
  have hi := op_inverse_apply ((ha.mono hb).isUnit hc)
  rwa [← hsub] at hi

/-- The conditional resolvent bound with canonical bounded inverses. -/
theorem conditional_resolvent_le_inverse [CompleteSpace H] (ha : SymOp A)
    (hl : OpCoercive A c) (hc : 0 < c)
    (hsub : C.E (Ring.inverse B) =
      Ring.inverse (A + dₘ - energy (C.E (Ring.inverse B))))
    (hmajor : OpLe (energy (C.E (Ring.inverse B))) dₘ) :
    OpLe (C.E (Ring.inverse B)) (Ring.inverse A) :=
  conditional_resolvent_le ha (hl.posOp hc.le) (op_inverse_apply (hl.isUnit hc))
    (subordination_right hl hc hsub hmajor) hmajor

/-- The scalar comparison can be made before compression. The function `ρ` maps base
functions to their deterministic corner operators. -/
theorem self_energy_majorant {ι : Type*} {g gStar m : ι → ℝ} {r : ℝ → ℝ}
    {gLow gHigh : ℝ}
    {ρ : (ι → ℝ) → (H →L[ℝ] H)} (hρ : ∀ f k, f ≤ k → OpLe (ρ f) (ρ k))
    (hr : MonotoneOn r (Set.Icc gLow gHigh)) (hg : g ≤ gStar)
    (hl : ∀ i, gLow ≤ g i) (hu : ∀ i, gStar i ≤ gHigh)
    (hm : ∀ i, r (gStar i) ≤ m i) : OpLe (ρ (r ∘ g)) (ρ m) :=
  hρ _ _ fun i => (hr ⟨hl i, (hg i).trans (hu i)⟩
    ⟨(hl i).trans (hg i), hu i⟩ (hg i)).trans (hm i)

theorem DetExpectation.matrixTrace_eq (C : DetExpectation τ) (hd : C.E D = D)
    (R : H →L[ℝ] H) : matrixTrace τ D R = matrixTrace τ D (C.E R) := by
  have hf (i : Fin 2) : C.E (sourceLetter D i) = sourceLetter D i := by
    fin_cases i
    · exact C.unital
    · exact hd
  ext i j
  rw [matrixTrace_apply, matrixTrace_apply, ← C.trace, C.right _ (hf j), C.left _ (hf i)]

theorem physical_matrix_trace_le_det (hτ : PositiveState τ) (hd : SymOp D)
    (hfix : C.E D = D) (hr : SymOp R) (ha : SymOp A) (hp : PosOp A)
    (ht : ∀ x, A (T x) = x) (hsub : ∀ x, (A + dₘ - energy (C.E R)) (C.E R x) = x)
    (hmajor : OpLe (energy (C.E R)) dₘ) : matrixTrace τ D R ≤ matrixTrace τ D T := by
  rw [C.matrixTrace_eq hfix]
  exact matrixTrace_mono hτ hd (C.symm _ hr) (op_inverse_symm ha ht)
    (conditional_resolvent_le ha hp ht hsub hmajor)

variable {d : DysonData H}

/-- Transfer a deterministic certificate with the same strict margin.
Physical coercivity comes from the inner test and is a separate hypothesis. -/
theorem physical_supersolution_of_det [CompleteSpace H] {C : DetExpectation d.τ}
    (hs : S.PosDef) (hc : 0 < c) (he : 0 < ε) (hl : OpCoercive (d.prec z₀ S) c)
    (hfix : C.E d.D₁ = d.D₁) (ha : SymOp A) (hp : PosOp A) (ht : ∀ x, A (T x) = x)
    (hsub : ∀ x, (A + dₘ - energy (C.E (d.res z₀ S))) (C.E (d.res z₀ S) x) = x)
    (hmajor : OpLe (energy (C.E (d.res z₀ S))) dₘ)
    (hdet : matrixTrace d.τ d.D₁ T ≤ S - ε • (1 : Mat)) :
    d.StrictSupersolution z₀ S c ε := by
  have hr : SymOp (d.res z₀ S) :=
    op_inverse_symm (d.prec_symm z₀ S) (op_inverse_apply (hl.isUnit hc))
  exact ⟨hs, hc, he, hl, (physical_matrix_trace_le_det d.positive d.symm₁ hfix hr
    ha hp ht hsub hmajor).trans hdet⟩

/-- The physical fixed point for every larger spectral parameter. The comparison
letter is `(3/4)b PhP` and the subtracted majorant is `Pd(s)P`. -/
theorem physical_fixed_point [CompleteSpace H] {C : DetExpectation d.τ}
    {b a : ℝ} {h : H →L[ℝ] H}
    (hs : S.PosDef) (hc : 0 < c) (he : 0 < ε) (hl : OpCoercive (d.prec z₀ S) c)
    (hfix : C.E d.D₁ = d.D₁)
    (hA : A = comparisonPrecision (d.prec z₀ S) b h dₘ)
    (ha : SymOp A) (ha' : OpCoercive A a) (hpos : 0 < a)
    (hsub : C.E (d.res z₀ S) = Ring.inverse
      (d.prec z₀ S + (3 / 4 * b) • h - energy (C.E (d.res z₀ S))))
    (hmajor : OpLe (energy (C.E (d.res z₀ S))) dₘ)
    (hdet : matrixTrace d.τ d.D₁ (Ring.inverse A) ≤ S - ε • (1 : Mat))
    (hz : z₀ ≤ z) :
    d.StrictSupersolution z₀ S c ε ∧
      ∃ M ∈ Set.Icc 0 (S - ε • (1 : Mat)), d.Phi z M = M ∧
        ∀ N ∈ Set.Icc 0 S, d.Phi z N = N → N = M := by
  have heq : d.prec z₀ S + (3 / 4 * b) • h = A + dₘ := by
    rw [hA, comparisonPrecision, sub_add_cancel]
  rw [heq] at hsub
  have hi := subordination_right ha' hpos hsub hmajor
  have s := physical_supersolution_of_det hs hc he hl hfix ha (ha'.posOp hpos.le)
    (op_inverse_apply (ha'.isUnit hpos)) hi hmajor hdet
  obtain ⟨M, hm, hf, _, hu⟩ := s.schwinger_dyson hz
  exact ⟨s, M, hm, hf, hu⟩

/-! ## Reading the certificate on the deterministic free product -/

/-- The continuous version of `vectorState`. -/
def vectorFunctional (ξ : H) : (H →L[ℝ] H) →L[ℝ] ℝ :=
  (innerSL ℝ ξ).comp (ContinuousLinearMap.apply ℝ H ξ)

theorem vectorFunctional_apply (ξ : H) (A : H →L[ℝ] H) :
    vectorFunctional ξ A = ⟪ξ, A ξ⟫ := rfl

theorem vectorFunctional_positive (ξ : H) : PositiveState (vectorFunctional ξ) :=
  fun _ h => h ξ

/-- Extract the matrix test from the compressed form by testing on scalar multiples of
one unit vector in the range of the projection. -/
theorem matrixTrace_le_of_compression {ξ : H} {P : H →L[ℝ] H}
    (hu : ⟪ξ, ξ⟫ = 1) (hξ : P ξ = ξ) (hd : SymOp D) (hr : SymOp R)
    (hn : N.IsHermitian)
    (ht : ∀ v : Column 2 H, let w := diagAct P v
      ⟪sourceRow D w, R (sourceRow D w)⟫ ≤ ⟪w, matrixLift N w⟫) :
    matrixTrace (vectorFunctional ξ) D R ≤ N := by
  rw [Matrix.le_iff, posSemidef_iff_dotProduct_mulVec]
  refine ⟨hn.sub (matrixTrace_symm (vectorFunctional_positive ξ) hd hr), fun v => ?_⟩
  rw [sub_mulVec, dotProduct_sub, sub_nonneg]
  let w : Column 2 H := WithLp.toLp 2 fun i => v i • ξ
  have he : diagAct P w = w := by
    ext i
    simp [diagAct, w, hξ]
  have h := ht w
  dsimp only at h
  rw [he] at h
  have h₁ : ⟪w, matrixLift N w⟫ = star v ⬝ᵥ N *ᵥ v := by
    rw [real_inner_self_eq_norm_sq] at hu
    simp [w, matrixLift, PiLp.inner_apply, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, hu, dotProduct, mulVec, Fin.sum_univ_two]
    ring
  have h₂ : ⟪sourceRow D w, R (sourceRow D w)⟫ =
      star v ⬝ᵥ matrixTrace (vectorFunctional ξ) D R *ᵥ v := by
    simp [w, sourceRow, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, matrixTrace_apply, vectorFunctional_apply, sourceLetter,
      dotProduct, mulVec, Fin.sum_univ_two, hd _ _]
    ring
  rwa [h₁, h₂] at h

/-- Convert the strict comparison of finite matrices to a uniform margin. -/
theorem Dyson.exists_margin (hm : M.PosDef) : ∃ e : ℝ, 0 < e ∧ e • (1 : Mat) ≤ M := by
  let h := hm.isHermitian
  let e := min (h.eigenvalues 0) (h.eigenvalues 1)
  refine ⟨e, lt_min (hm.eigenvalues_pos _) (hm.eigenvalues_pos _), ?_⟩
  let U : Mat := h.eigenvectorUnitary
  have hd : (diagonal (fun i => h.eigenvalues i - e)).PosSemidef := by
    apply posSemidef_diagonal_iff.mpr
    intro i
    apply sub_nonneg.mpr
    fin_cases i
    · exact min_le_left _ _
    · exact min_le_right _ _
  have he : M = U * diagonal h.eigenvalues * Uᴴ := by
    simpa only [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      RCLike.ofReal_real_eq_id, Function.id_comp] using h.spectral_theorem
  have hu : U * Uᴴ = 1 := h.eigenvectorUnitary.property.2
  have he' : diagonal (fun i => h.eigenvalues i - e) =
      diagonal h.eigenvalues - e • (1 : Mat) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  have hp := hd.mul_mul_conjTranspose_same U
  rw [he', mul_sub, sub_mul, ← he, mul_smul_comm, mul_one, smul_mul_assoc, hu] at hp
  exact Matrix.le_iff.mpr hp

/-- Strict matrix order gives the quantitative form used by the Picard theorem. -/
theorem DysonData.strictSupersolution_of_posDef (hs : S.PosDef) (hc : 0 < c)
    (hl : OpCoercive (d.prec z₀ S) c) (hm : (S - d.Phi z₀ S).PosDef) :
    ∃ ε : ℝ, d.StrictSupersolution z₀ S c ε := by
  obtain ⟨ε, he, hb⟩ := Dyson.exists_margin hm
  exact ⟨ε, hs, hc, he, hl, le_sub_comm.mp hb⟩

namespace Realization

open MeasureTheory Degree8

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

/-- The realization supplies a positive comparison precision and its right inverse. -/
theorem comparison_inverse :
    let A := precision (Realization.D₀ μ) (D₁ μ) Degree8.z outerMatrix
    SymOp A ∧ PosOp A ∧ ∀ x, A (inverse μ x) = x := by
  intro A
  refine ⟨Paley.Tree.precision_symm (D₀_symm μ) (D₁_symm μ) _ _, ?_, ?_⟩
  · unfold A
    rw [precision_eq_matrixPrecision]
    exact product_pos μ
  · intro x
    unfold A
    rw [precision_eq_matrixPrecision]
    exact product_right_inverse μ x

/-- Any strict two-source Gram certificate on the tree gives the required trace margin. -/
theorem deterministic_trace_margin (hn : (outerMatrix - N).PosDef)
    (ht : ∀ v : Column 2 (Realization.H μ), let w := diagAct (P₁ μ) v
      ⟪sourceRow (D₁ μ) w, inverse μ (sourceRow (D₁ μ) w)⟫ ≤ ⟪w, matrixLift N w⟫) :
    ∃ e : ℝ, 0 < e ∧ matrixTrace (vectorFunctional (productVacuum μ)) (D₁ μ) (inverse μ)
      ≤ outerMatrix - e • (1 : Mat) := by
  have hs : SymOp (matrixPrecision Degree8.z (Realization.D₀ μ) (D₁ μ) outerMatrix) := by
    rw [← precision_eq_matrixPrecision]
    exact Paley.Tree.precision_symm (D₀_symm μ) (D₁_symm μ) _ _
  have hr : SymOp (inverse μ) := by
    intro x y
    simpa only [product_right_inverse] using (hs (inverse μ x) (inverse μ y)).symm
  have hm : N.IsHermitian := by
    simpa only [sub_sub_cancel] using outerMatrix_posDef.isHermitian.sub hn.isHermitian
  obtain ⟨e, he, hb⟩ := Dyson.exists_margin hn
  exact ⟨e, he, (matrixTrace_le_of_compression (productVacuum_unit μ)
    (productVacuum_fixed μ).1 (D₁_symm μ) hr hm ht).trans (le_sub_comm.mp hb)⟩

theorem deterministic_trace_margin_of_checks {bits : ℕ → ℕ}
    (checks : ∀ p ≤ 384, OuterFiber.checkSchur p (bits p) = true) :
    ∃ e : ℝ, 0 < e ∧ matrixTrace (vectorFunctional (productVacuum μ)) (D₁ μ) (inverse μ)
      ≤ outerMatrix - e • (1 : Mat) :=
  deterministic_trace_margin μ (N := OuterFiber.integrated) outer_integrated_posDef
    (product_hinner μ checks)

open OuterFiber

/-- A time-domain Gram witness can replace the grid, by summing its two-source
variational estimate over the Gram decomposition in `product_inner`. -/
theorem deterministic_trace_margin_of_gram (hn : (outerMatrix - N).PosDef)
    (hgram : ∀ (x : Fin 2 → ℝ) (u : OuterFiber.Test),
      2 * pairing x u - treeForm u ≤ x ⬝ᵥ (N *ᵥ x)) :
    ∃ e : ℝ, 0 < e ∧ matrixTrace (vectorFunctional (productVacuum μ)) (D₁ μ) (inverse μ)
      ≤ outerMatrix - e • (1 : Mat) := by
  apply deterministic_trace_margin μ hn
  intro v w
  apply le_of_forall_pos_le_add
  intro δ hδ
  obtain ⟨n, x, u, hx, h⟩ := product_inner μ v δ hδ
  have hq : ⟪w, matrixLift N w⟫ = ∑ a, x a ⬝ᵥ N *ᵥ x a := by
    change ∀ i j, ⟪w i, w j⟫ = ∑ a, x a i * x a j at hx
    simp only [PiLp.inner_apply, matrixLift, inner_sum, real_inner_smul_right, hx,
      dotProduct, mulVec, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => by ring
  rw [hq]
  exact h.trans (add_le_add_left (Finset.sum_le_sum fun i _ => hgram (x i) (u i)) _)

/-- Transfer the tree estimate to a physical representation. The deterministic source
moments identify the two representations, which can act on different Hilbert spaces. -/
theorem physical_of_tree_gram [CompleteSpace H] {C : DetExpectation d.τ}
    (hn : (outerMatrix - N).PosDef)
    (hgram : ∀ (x : Fin 2 → ℝ) (u : OuterFiber.Test),
      2 * pairing x u - treeForm u ≤ x ⬝ᵥ (N *ᵥ x))
    (hc : 0 < c) (hl : OpCoercive (d.prec Degree8.z outerMatrix) c)
    (hfix : C.E d.D₁ = d.D₁) (ha : SymOp A) (hp : PosOp A) (ht : ∀ x, A (T x) = x)
    (hsub : ∀ x, (A + dₘ - energy (C.E (d.res Degree8.z outerMatrix)))
      (C.E (d.res Degree8.z outerMatrix) x) = x)
    (hmajor : OpLe (energy (C.E (d.res Degree8.z outerMatrix))) dₘ)
    (hrep : matrixTrace d.τ d.D₁ T =
      matrixTrace (vectorFunctional (productVacuum μ)) (D₁ μ) (inverse μ)) :
    ∃ e : ℝ, d.StrictSupersolution Degree8.z outerMatrix c e ∧
      ∀ w : ℝ, (Degree8.z : ℝ) ≤ w → ∃! M ∈ Set.Icc 0 outerMatrix, d.Phi w M = M := by
  obtain ⟨e, he, hb⟩ := deterministic_trace_margin_of_gram μ hn hgram
  have s := physical_supersolution_of_det outerMatrix_posDef hc he hl hfix ha hp ht
    hsub hmajor (hrep.trans_le hb)
  exact ⟨e, s, fun _ hw => s.unique_fixed_point hw⟩

end Realization

end Paley.Tree
