/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Tree.WeightedFaceCert
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The five-face test for a clique state

The joint law in Sections 12–13 is exchangeable. Its two- and three-face moments
need not factor. We treat the independent product separately. Both calculations
use the tensor interpolation in `WeightedFaceCert`.

The projection bound is $F₀ G F₀^* ≤ A$. Thus positivity applies to the sandwich
of $A - F₀ G F₀^*$, and the opposite difference gives the left side of the
weighted test with its original sign.
-/

public section

namespace Paley.Tree

open MeasureTheory Finset Matrix

noncomputable section

variable {m : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- The marginal information in the five-face theorem. -/
structure CliqueFaceLaw (μ : Measure ℝ) [IsProbabilityMeasure μ] (c : ℝ) : Prop where
  positive : 0 < c
  support : ∀ᵐ x ∂μ, x ∈ Set.Icc (-2 : ℝ) 2
  mean : c ≤ ∫ x, x ∂μ

/-- The cells cover the vertex support. Interpolation is zero outside the cells. -/
structure FaceGrid (t : Fin (m + 2) → ℝ) : Prop where
  mono : StrictMono t
  left : t 0 ≤ -2
  right : 2 ≤ t (Fin.last (m + 1))

variable {t : Fin (m + 2) → ℝ}

private theorem FaceGrid.cell (ht : FaceGrid t) {x : ℝ} (hx : x ∈ Set.Icc (-2 : ℝ) 2) :
    ∃ (i : Fin (m + 1)) (s : ℝ), 0 ≤ s ∧ s ≤ 1 ∧
      x = (1 - s) * t i.castSucc + s * t i.succ :=
  exists_knot_convex t (fun i => ht.mono.monotone (Fin.castSucc_le_succ i))
    (ht.left.trans hx.1) (hx.2.trans ht.right)

theorem FaceGrid.continuousOn (ht : FaceGrid t) (v : Fin (m + 2) → ℝ) :
    ContinuousOn (piecewiseLinear t v) (Set.Icc (-2 : ℝ) 2) := by
  let S := fun i : Fin (m + 1) => Set.Icc (t i.castSucc) (t i.succ)
  refine ((locallyFinite_of_finite S).continuousOn_iUnion (fun _ => isClosed_Icc)
    (g := piecewiseLinear t v) ?_).mono ?_
  · intro i
    have h : Continuous (cellLine t v i) := by unfold cellLine; fun_prop
    exact h.continuousOn.congr fun _ hx => piecewiseLinear_on_cell v ht.mono i hx
  · intro x hx
    obtain ⟨i, s, hs, hu, rfl⟩ := ht.cell hx
    have hd := sub_nonneg.mpr (ht.mono.monotone (Fin.castSucc_le_succ i))
    exact Set.mem_iUnion.mpr ⟨i, by
      constructor
      · linarith only [mul_nonneg hs hd]
      · linarith only [mul_nonneg (sub_nonneg.mpr hu) hd]⟩

/-- The nodal basis used by the certificate. -/
@[expose] def faceHat (t : Fin (m + 2) → ℝ) (i : Fin (m + 2)) :=
  piecewiseLinear t (fun j => if j = i then 1 else 0)

private theorem FaceGrid.expand (ht : FaceGrid t) (v : Fin (m + 2) → ℝ)
    {x : ℝ} (hx : x ∈ Set.Icc (-2 : ℝ) 2) :
    ∑ i, faceHat t i x * v i = piecewiseLinear t v x := by
  obtain ⟨i, s, hs, hu, rfl⟩ := ht.cell hx
  simp only [faceHat, piecewiseLinear_affine _ ht.mono i hs hu, add_mul, sum_add_distrib,
    mul_assoc, ← mul_sum]
  simp

private theorem FaceGrid.const (ht : FaceGrid t) {x : ℝ} (hx : x ∈ Set.Icc (-2 : ℝ) 2) :
    piecewiseLinear t (fun _ => 1) x = 1 := by
  obtain ⟨i, s, hs, hu, rfl⟩ := ht.cell hx
  rw [piecewiseLinear_affine _ ht.mono i hs hu]
  ring

private theorem FaceGrid.coord (ht : FaceGrid t) {x : ℝ} (hx : x ∈ Set.Icc (-2 : ℝ) 2) :
    piecewiseLinear t t x = x := by
  obtain ⟨i, s, hs, hu, rfl⟩ := ht.cell hx
  exact piecewiseLinear_affine t ht.mono i hs hu

private theorem integrable_of_compact_ae {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν]
    {s : Set X} (hs : IsCompact s) (hν : ∀ᵐ x ∂ν, x ∈ s) {f : X → ℝ}
    (hf : ContinuousOn f s) : Integrable f ν := by
  have h := hf.integrableOn_compact (μ := ν) hs
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hν] at h

/-- Bilinear interpolation of the kernel at two faces. -/
@[expose] def kernelInterp (t : Fin (m + 2) → ℝ) (K : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)
    (x y : ℝ) : ℝ :=
  ∑ i, faceHat t i x * ∑ j, K i j * faceHat t j y

private theorem hat_integrable (ht : FaceGrid t) (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc (-2 : ℝ) 2)
    (i : Fin (m + 2)) : Integrable (faceHat t i) μ :=
  integrable_of_compact_ae isCompact_Icc hμ (ht.continuousOn _)

/-- Integrating the interpolated kernel gives the quadratic form on the mean hat vector. -/
theorem integral_kernelInterp_eq (ht : FaceGrid t) (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc (-2 : ℝ) 2)
    (K : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) :
    (∫ x, ∫ y, kernelInterp t K x y ∂μ ∂μ) =
      let v := fun i => ∫ x, faceHat t i x ∂μ
      v ⬝ᵥ K *ᵥ v := by
  let v := fun i => ∫ x, faceHat t i x ∂μ
  have h (x : ℝ) : (∫ y, kernelInterp t K x y ∂μ) =
      ∑ i, faceHat t i x * (K *ᵥ v) i := by
    unfold kernelInterp
    rw [integral_finsetSum _ (fun i _ => Integrable.const_mul
      (integrable_finsetSum _ fun j _ => (hat_integrable ht hμ j).const_mul (K i j)) _)]
    refine sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, integral_finsetSum _ (fun j _ =>
      (hat_integrable ht hμ j).const_mul (K i j))]
    simp only [integral_const_mul, mulVec, dotProduct, v]
  simp_rw [h]
  rw [integral_finsetSum _ (fun i _ => (hat_integrable ht hμ i).mul_const _)]
  simp only [integral_mul_const, dotProduct, v]

theorem integral_kernelInterp_nonneg (ht : FaceGrid t)
    (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc (-2 : ℝ) 2)
    {K : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ} (hK : K.PosSemidef) :
    0 ≤ ∫ x, ∫ y, kernelInterp t K x y ∂μ ∂μ := by
  rw [integral_kernelInterp_eq ht hμ]
  simpa only [star_trivial] using hK.dotProduct_mulVec_nonneg
    (fun i => ∫ x, faceHat t i x ∂μ)

private abbrev Index (m : ℕ) := Fin 5 → Fin (m + 2)

variable {ν : Measure (Fin 5 → ℝ)} [IsProbabilityMeasure ν]

private theorem basis_integrable (ht : FaceGrid t)
    (hs : ∀ᵐ x ∂ν, ∀ i, x i ∈ Set.Icc (-2 : ℝ) 2) (u : Index m) :
    Integrable (faceBasis t u) ν := by
  let S := Set.univ.pi (fun _ : Fin 5 => Set.Icc (-2 : ℝ) 2)
  have hS : IsCompact S := isCompact_univ_pi fun _ => isCompact_Icc
  refine integrable_of_compact_ae hS (hs.mono fun x hx i _ => hx i) ?_
  unfold faceBasis
  exact continuousOn_finsetProd _ fun i _ =>
    (ht.continuousOn _).comp (continuous_apply i).continuousOn fun _ hx => hx i (Set.mem_univ _)

/-- Integrate the tensor interpolant of arbitrary data on the finite grid. -/
private def gridMean (t : Fin (m + 2) → ℝ) (ν : Measure (Fin 5 → ℝ)) :
    (Index m → ℝ) →ₗ[ℝ] ℝ where
  toFun F := ∑ u, (∫ x, faceBasis t u x ∂ν) * F u
  map_add' F G := by simp only [Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' r F := by
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm ..

private theorem gridMean_eq (ht : FaceGrid t)
    (hs : ∀ᵐ x ∂ν, ∀ i, x i ∈ Set.Icc (-2 : ℝ) 2) (F : Index m → ℝ) :
    gridMean t ν F = ∫ x, ∑ u, faceBasis t u x * F u ∂ν := by
  rw [integral_finsetSum _ fun u _ => (basis_integrable ht hs u).mul_const (F u)]
  simp only [integral_mul_const, gridMean, LinearMap.coe_mk, AddHom.coe_mk]

private theorem gridMean_tensor (ht : FaceGrid t)
    (hs : ∀ᵐ x ∂ν, ∀ i, x i ∈ Set.Icc (-2 : ℝ) 2) (a : Fin 5 → Fin (m + 2) → ℝ) :
    gridMean t ν (fun u => ∏ i, a i (u i)) =
      ∫ x, ∏ i, piecewiseLinear t (a i) (x i) ∂ν := by
  rw [gridMean_eq ht hs]
  apply integral_congr_ae
  filter_upwards [hs] with x hx
  simp_rw [show ∀ i, piecewiseLinear t (a i) (x i) = ∑ j, faceHat t j (x i) * a i j from
    fun i => (ht.expand (a i) (hx i)).symm]
  rw [Fintype.prod_sum]
  simp only [prod_mul_distrib, faceBasis, faceHat]

private def selectThree {A : Type} [One A] (i j k : Fin 5) (a b d : A) (r : Fin 5) :=
  if i = r then a else if j = r then b else if k = r then d else 1

private theorem prod_selectThree {A : Type} [One A] {i j k : Fin 5}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (a b d : A)
    (F : Fin 5 → A → ℝ) (hF : ∀ i, F i 1 = 1) :
    ∏ r, F r (selectThree i j k a b d r) = F i a * F j b * F k d := by
  have h (r : Fin 5) : F r (selectThree i j k a b d r) =
      (if i = r then F r a else 1) * (if j = r then F r b else 1) *
        (if k = r then F r d else 1) := by
    unfold selectThree
    split_ifs <;> simp_all
  simp only [h, prod_mul_distrib, prod_ite_eq, mem_univ, ite_true]

private theorem gridMean_three (ht : FaceGrid t)
    (hs : ∀ᵐ x ∂ν, ∀ i, x i ∈ Set.Icc (-2 : ℝ) 2)
    {i j k : Fin 5} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (a b d : Fin (m + 2) → ℝ) :
    gridMean t ν (fun u => a (u i) * b (u j) * d (u k)) =
      ∫ x, piecewiseLinear t a (x i) * piecewiseLinear t b (x j) *
        piecewiseLinear t d (x k) ∂ν := by
  have h := gridMean_tensor ht hs (selectThree i j k a b d)
  have he (u : Index m) : ∏ r, selectThree i j k a b d r (u r) =
      a (u i) * b (u j) * d (u k) :=
    prod_selectThree hij hik hjk a b d (fun r v => v (u r)) (fun _ => rfl)
  simp_rw [he] at h
  refine h.trans (integral_congr_ae ?_)
  filter_upwards [hs] with x hx
  exact prod_selectThree hij hik hjk a b d (fun r v => piecewiseLinear t v (x r))
    (fun r => ht.const (hx r))

private theorem gridMean_two (ht : FaceGrid t)
    (hs : ∀ᵐ x ∂ν, ∀ i, x i ∈ Set.Icc (-2 : ℝ) 2) {i j : Fin 5} (hij : i ≠ j)
    (a b : Fin (m + 2) → ℝ) :
    gridMean t ν (fun u => a (u i) * b (u j)) =
      ∫ x, piecewiseLinear t a (x i) * piecewiseLinear t b (x j) ∂ν := by
  obtain ⟨k, hik, hjk⟩ := (show ∀ i j : Fin 5, ∃ k, i ≠ k ∧ j ≠ k by decide) i j
  have h := gridMean_three ht hs hij hik hjk a b (fun _ => 1)
  simp only [mul_one] at h
  refine h.trans (integral_congr_ae ?_)
  filter_upwards [hs] with x hx
  rw [ht.const (hx k), mul_one]

private theorem gridMean_one (ht : FaceGrid t)
    (hs : ∀ᵐ x ∂ν, ∀ i, x i ∈ Set.Icc (-2 : ℝ) 2) (i : Fin 5)
    (a : Fin (m + 2) → ℝ) :
    gridMean t ν (fun u => a (u i)) = ∫ x, piecewiseLinear t a (x i) ∂ν := by
  obtain ⟨j, hij⟩ := exists_ne i
  have h := gridMean_two ht hs hij.symm a (fun _ => 1)
  simp only [mul_one] at h
  refine h.trans (integral_congr_ae ?_)
  filter_upwards [hs] with x hx
  rw [ht.const (hx j), mul_one]

private theorem pi_three (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {i j k : Fin 5} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (a b d : ℝ → ℝ) :
    (∫ x, a (x i) * b (x j) * d (x k) ∂Measure.pi (fun _ : Fin 5 => μ)) =
      (∫ x, a x ∂μ) * (∫ x, b x ∂μ) * ∫ x, d x ∂μ := by
  have h := integral_fintype_prod_eq_prod (μ := fun _ : Fin 5 => μ)
    (selectThree i j k a b d)
  have he (x : Fin 5 → ℝ) : ∏ r, selectThree i j k a b d r (x r) =
      a (x i) * b (x j) * d (x k) :=
    prod_selectThree hij hik hjk a b d (fun r v => v (x r)) (fun _ => rfl)
  simp_rw [he] at h
  exact h.trans (prod_selectThree hij hik hjk a b d (fun _ v => ∫ x, v x ∂μ)
    (fun _ => by simp))

private theorem pi_two (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {i j : Fin 5} (hij : i ≠ j) (a b : ℝ → ℝ) :
    (∫ x, a (x i) * b (x j) ∂Measure.pi (fun _ : Fin 5 => μ)) =
      (∫ x, a x ∂μ) * ∫ x, b x ∂μ := by
  obtain ⟨k, hik, hjk⟩ := (show ∀ i j : Fin 5, ∃ k, i ≠ k ∧ j ≠ k by decide) i j
  simpa using pi_three μ hij hik hjk a b (fun _ => 1)

section Arithmetic

variable {I : Type} (E : (I → ℝ) →ₗ[ℝ] ℝ)

private theorem mean_add (a b : I → ℝ) :
    E (fun x => a x + b x) = E a + E b := E.map_add a b

private theorem mean_sub (a b : I → ℝ) :
    E (fun x => a x - b x) = E a - E b := E.map_sub a b

private theorem mean_mul (r : ℝ) (a : I → ℝ) :
    E (fun x => r * a x) = r * E a := E.map_smul r a

private theorem mean_sum {ι : Type} [Fintype ι] (a : ι → I → ℝ) :
    E (fun x => ∑ i, a i x) = ∑ i, E (a i) := by
  rw [← map_sum]
  congr 1
  funext x
  exact (Finset.sum_apply x _ a).symm

private theorem mean_faceSum {n : ℕ} (L : ((Fin 5 → Fin n) → ℝ) →ₗ[ℝ] ℝ)
    (a : Fin n → ℝ) (b : Fin n → Fin n → ℝ) (d : Fin n → Fin n → Fin n → ℝ)
    (A B D : ℝ) (ha : ∀ i, L (fun u => a (u i)) = A)
    (hb : ∀ i j, i ≠ j → L (fun u => b (u i) (u j)) = B)
    (hd : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → L (fun u => d (u i) (u j) (u k)) = D) :
    L (fun u => faceSum a b d (List.ofFn u)) = 5 * A + 10 * B + 10 * D := by
  have h (u : Fin 5 → Fin n) : List.ofFn u = [u 0, u 1, u 2, u 3, u 4] := by
    simp only [List.ofFn_succ, List.ofFn_zero]
    rfl
  simp (disch := decide) only [h, faceSum_five, mean_add, ha, hb, hd]
  ring

end Arithmetic

namespace FaceData

variable (w : FaceData (m + 2))

/-- Interpolate the adjusted values at the knots, including the quadratic correction. -/
@[expose] def adjAInterp := piecewiseLinear w.knots w.adjustedA

@[expose] def hInterp := piecewiseLinear w.knots (fun i => (w.h i : ℝ) / w.D)

@[expose] def fInterp := piecewiseLinear w.knots w.f

theorem fInterp_eq (ht : FaceGrid w.knots) {x : ℝ} (hx : x ∈ Set.Icc (-2 : ℝ) 2) :
    w.fInterp x = w.weight x := by
  obtain ⟨i, s, hs, hu, rfl⟩ := ht.cell hx
  rw [fInterp, piecewiseLinear_affine _ ht.mono i hs hu]
  unfold f weight
  ring

private theorem mean_form (ht : FaceGrid w.knots)
    (hs : ∀ᵐ x ∂ν, ∀ i, x i ∈ Set.Icc (-2 : ℝ) 2)
    (A Z H K T : ℝ)
    (ha : ∀ i, (∫ x, w.adjAInterp (x i) ∂ν) = A)
    (hz : ∀ i, (∫ x, x i ∂ν) = Z)
    (hh : ∀ i j, i ≠ j → (∫ x, w.hInterp (x i) * w.fInterp (x j) ∂ν) = H)
    (hk : ∀ i j, i ≠ j → gridMean w.knots ν (fun u => w.kernel (u i) (u j)) = K)
    (hf : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      (∫ x, x i * w.fInterp (x j) * w.fInterp (x k) ∂ν) = T) :
    (∫ x, w.form x ∂ν) = A - (w.alpha : ℝ) / w.D * (Z - w.target) +
      2 * w.target * H - K + 3 / 4 * w.target * (1 + (w.g : ℝ) / w.D) * T := by
  let L := gridMean w.knots ν
  have hz' (i : Fin 5) : L (fun u => w.knots (u i)) = Z := by
    refine (gridMean_one ht hs i _).trans (Eq.trans ?_ (hz i))
    exact integral_congr_ae (hs.mono fun _ hx => ht.coord (hx i))
  have hc : L (fun _ => w.target) = w.target := by
    have h := gridMean_one ht hs 0 (fun _ => w.target)
    refine h.trans (Eq.trans (integral_congr_ae ?_) (integral_const (μ := ν) w.target |>.trans ?_))
    · filter_upwards [hs] with x hx
      obtain ⟨i, s, hl, hu, he⟩ := ht.cell (hx 0)
      rw [he, piecewiseLinear_affine _ ht.mono i hl hu]
      ring
    · simp
  have hh' (i j : Fin 5) (hij : i ≠ j) :
      L (fun u => (w.h (u i) : ℝ) / w.D * w.f (u j)) = H :=
    (gridMean_two ht hs hij (fun r => (w.h r : ℝ) / w.D) w.f).trans (hh i j hij)
  have hf' (i j k : Fin 5) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      L (fun u => w.knots (u i) * w.f (u j) * w.f (u k)) = T := by
    refine (gridMean_three ht hs hij hik hjk w.knots w.f w.f).trans
      (Eq.trans ?_ (hf i j k hij hik hjk))
    apply integral_congr_ae
    filter_upwards [hs] with x hx
    rw [ht.coord (hx i)]
    rfl
  change (∫ x, ∑ u, faceBasis w.knots u x * faceSum w.one w.two w.three (List.ofFn u) ∂ν) = _
  rw [← gridMean_eq ht hs]
  refine (mean_faceSum L w.one w.two w.three
    ((A - (w.alpha : ℝ) / w.D * (Z - w.target)) / 5)
    ((w.target * (H + H) - K) / 10)
    (w.target * (1 + (w.g : ℝ) / w.D) * (T + T + T) / 40) ?_ ?_ ?_).trans (by ring)
  · intro i
    have h : L (fun u => w.adjustedA (u i)) = A :=
      (gridMean_one ht hs i _).trans (ha i)
    simp only [one, div_eq_inv_mul (b := (5 : ℝ)), mean_mul, mean_sub, h, hz', hc]
  · intro i j hij
    simp only [two, div_eq_inv_mul (b := (10 : ℝ)), mean_mul, mean_sub, mean_add,
      hh' i j hij, hh' j i hij.symm, L, hk i j hij]
  · intro i j k hij hik hjk
    simp only [three, div_eq_inv_mul (b := (40 : ℝ)), mean_mul, mean_add,
      hf' i j k hij hik hjk, hf' j i k hij.symm hjk hik, hf' k i j hik.symm hjk.symm hij]

end FaceData

private theorem pi_support (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc (-2 : ℝ) 2) :
    ∀ᵐ x ∂Measure.pi (fun _ : Fin 5 => μ), ∀ i, x i ∈ Set.Icc (-2 : ℝ) 2 :=
  ae_all_iff.mpr fun i =>
    (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin 5 => μ) (i := i)).eventually hμ

private theorem pi_kernel (ht : FaceGrid t) (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc (-2 : ℝ) 2)
    (K : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) (i j : Fin 5) (hij : i ≠ j) :
    gridMean t (Measure.pi (fun _ : Fin 5 => μ)) (fun u => K (u i) (u j)) =
      ∫ x, ∫ y, kernelInterp t K x y ∂μ ∂μ := by
  let e := fun a b : Fin (m + 2) => if b = a then (1 : ℝ) else 0
  have he (u : Index m) : K (u i) (u j) =
      ∑ a, ∑ b, K a b * (e a (u i) * e b (u j)) := by simp [e]
  rw [integral_kernelInterp_eq ht hμ]
  simp only [he, mean_sum, mean_mul, gridMean_two ht (pi_support hμ) hij, pi_two μ hij,
    mulVec, dotProduct, mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  exact mul_left_comm ..

/-- The independent five-draw identity, with both subtractions retained. -/
theorem integral_fiveFaceForm_eq (w : FaceData (m + 2)) (ht : FaceGrid w.knots)
    (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc (-2 : ℝ) 2) :
    (∫ x, w.form x ∂Measure.pi (fun _ : Fin 5 => μ)) =
      (∫ x, w.adjAInterp x ∂μ) - (w.alpha : ℝ) / w.D * ((∫ x, x ∂μ) - w.target) +
      2 * w.target * (∫ x, w.hInterp x ∂μ) * (∫ x, w.fInterp x ∂μ) -
      (∫ x, ∫ y, kernelInterp w.knots w.kernel x y ∂μ ∂μ) +
      3 / 4 * w.target * (1 + (w.g : ℝ) / w.D) * (∫ x, w.fInterp x ∂μ) ^ 2 *
        (∫ x, x ∂μ) := by
  refine (w.mean_form ht (pi_support hμ) (∫ x, w.adjAInterp x ∂μ) (∫ x, x ∂μ)
    ((∫ x, w.hInterp x ∂μ) * ∫ x, w.fInterp x ∂μ)
    (∫ x, ∫ y, kernelInterp w.knots w.kernel x y ∂μ ∂μ)
    ((∫ x, x ∂μ) * (∫ x, w.fInterp x ∂μ) * ∫ x, w.fInterp x ∂μ)
    ?_ ?_ (fun _ _ hij => pi_two μ hij _ _) (pi_kernel ht hμ w.kernel) ?_).trans (by ring)
  · intro i
    exact integral_comp_eval (μ := fun _ : Fin 5 => μ) (i := i)
      (integrable_of_compact_ae isCompact_Icc hμ (ht.continuousOn w.adjustedA)).aestronglyMeasurable
  · intro i
    exact integral_comp_eval (μ := fun _ : Fin 5 => μ) (i := i) (f := fun x => x)
      measurable_id.aestronglyMeasurable
  · exact fun _ _ _ hij hik hjk => pi_three μ hij hik hjk (fun x => x) w.fInterp w.fInterp

alias fiveFaceForm_integral_eq := integral_fiveFaceForm_eq

private theorem form_integral_lower (w : FaceData (m + 2)) (ht : FaceGrid w.knots)
    (hs : ∀ᵐ x ∂ν, ∀ i, x i ∈ Set.Icc (-2 : ℝ) 2) {δ : ℝ}
    (hδ : ∀ x, (∀ i, x i ∈ Set.Icc (-2 : ℝ) 2) → δ ≤ w.form x) :
    δ ≤ ∫ x, w.form x ∂ν := by
  have hint : Integrable w.form ν := integrable_finsetSum _ fun u _ =>
    (basis_integrable ht hs u).mul_const (faceSum w.one w.two w.three (List.ofFn u))
  simpa using integral_mono_ae (integrable_const δ) hint (hs.mono hδ)

/-- The weighted expression when the three participating faces are independent. -/
@[expose] def iidFaceWeight (μ : Measure ℝ) (c ξ : ℝ) (a ℓ f : ℝ → ℝ) : ℝ :=
  (∫ x, a x ∂μ) + 2 * c * (∫ x, ℓ x ∂μ) * (∫ x, f x ∂μ) +
    3 / 4 * c * (1 + ξ) * (∫ x, f x ∂μ) ^ 2 * (∫ x, x ∂μ)

/-- The finite face test preserves the entire certified margin. -/
theorem lem_knots_contradiction (w : FaceData (m + 2)) (ht : FaceGrid w.knots)
    (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc (-2 : ℝ) 2) (hm : w.target ≤ ∫ x, x ∂μ)
    (ha : 0 ≤ (w.alpha : ℝ) / w.D) (hk : w.kernel.PosSemidef) {δ : ℝ}
    (hδ : ∀ x, (∀ i, x i ∈ Set.Icc (-2 : ℝ) 2) → δ ≤ w.form x) :
    δ ≤ iidFaceWeight μ w.target (w.g / (w.D : ℝ)) w.adjAInterp w.hInterp w.fInterp := by
  have h := form_integral_lower w ht (pi_support hμ) hδ
  rw [integral_fiveFaceForm_eq w ht hμ] at h
  unfold iidFaceWeight
  linarith only [h, mul_nonneg ha (sub_nonneg.mpr hm), integral_kernelInterp_nonneg ht hμ hk]

private theorem grid_of_endpoints (w : FaceData (m + 2)) (ht : StrictMono w.knots)
    (hd : 0 < w.D) (hl : w.t 0 = -2 * w.D) (hr : w.t (Fin.last (m + 1)) = 2 * w.D) :
    FaceGrid w.knots := by
  have hp : (0 : ℝ) < w.D := by exact_mod_cast hd
  refine ⟨ht, le_of_eq ?_, ge_of_eq ?_⟩
  · rw [FaceData.knots, div_eq_iff hp.ne']
    exact_mod_cast hl
  · rw [FaceData.knots, div_eq_iff hp.ne']
    exact_mod_cast hr

theorem weighted_grid : FaceGrid (m := 10) weightedData.knots :=
  grid_of_endpoints weightedData weighted_knots_strictMono (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem semiweight_grid : FaceGrid (m := 11) semiweightData.knots :=
  grid_of_endpoints semiweightData semiweight_knots_strictMono (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- Row 9, for the independent product of the marginal law. -/
theorem weighted_state_contradiction (law : CliqueFaceLaw μ (65785 / 100000))
    (h : iidFaceWeight μ (65785 / 100000) (weightedData.g / (weightedData.D : ℝ))
      weightedData.adjAInterp weightedData.hInterp weightedData.fInterp ≤ 0) : False := by
  rw [← weighted_target] at law h
  have hl := lem_knots_contradiction weightedData weighted_grid law.support law.mean
    weighted_signs.2 weighted_K_posDef.posSemidef (fun x hx => (weighted_fiveFace_gt x hx).le)
  exact (by norm_num : (0 : ℝ) < 3875 / 100000000).not_ge (hl.trans h)

/-- Row 11, for the independent product of the marginal law. -/
theorem semiweight_state_contradiction (law : CliqueFaceLaw μ (63299 / 100000))
    (h : iidFaceWeight μ (63299 / 100000) (semiweightData.g / (semiweightData.D : ℝ))
      semiweightData.adjAInterp semiweightData.hInterp semiweightData.fInterp ≤ 0) : False := by
  rw [← semiweight_target] at law h
  have hl := lem_knots_contradiction semiweightData semiweight_grid law.support law.mean
    semiweight_signs.2 semiweight_K_posDef.posSemidef
    (fun x hx => (semiweight_fiveFace_gt x hx).le)
  exact (by norm_num : (0 : ℝ) < 1236 / 10000000).not_ge (hl.trans h)

/-! ## Exchangeable faces -/

/-- The parts of exchangeability used in the test, together with the positive pair
correlation from conditioning on the three common marks in the five-face theorem. -/
structure ExchangeableFaces (μ : Measure ℝ) (ν : Measure (Fin 5 → ℝ)) : Prop where
  support : ∀ᵐ x ∂ν, ∀ i, x i ∈ Set.Icc (-2 : ℝ) 2
  marginal : ∀ (a : ℝ → ℝ), ContinuousOn a (Set.Icc (-2 : ℝ) 2) →
    ∀ i, (∫ x, a (x i) ∂ν) = ∫ x, a x ∂μ
  pair : ∀ (a b : ℝ → ℝ), ContinuousOn a (Set.Icc (-2 : ℝ) 2) →
    ContinuousOn b (Set.Icc (-2 : ℝ) 2) → ∀ i j, i ≠ j →
    (∫ x, a (x i) * b (x j) ∂ν) = ∫ x, a (x 0) * b (x 1) ∂ν
  triple : ∀ (f : ℝ → ℝ), ContinuousOn f (Set.Icc (-2 : ℝ) 2) →
    ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
    (∫ x, x i * f (x j) * f (x k) ∂ν) = ∫ x, f (x 0) * f (x 1) * x 2 ∂ν
  pair_nonneg : ∀ (a : ℝ → ℝ), ContinuousOn a (Set.Icc (-2 : ℝ) 2) →
    0 ≤ ∫ x, a (x 0) * a (x 1) ∂ν

/-- The expectation in the paper's weighted test, allowing dependent faces. -/
@[expose] def faceWeight (μ : Measure ℝ) (ν : Measure (Fin 5 → ℝ)) (c ξ : ℝ)
    (a ℓ f : ℝ → ℝ) : ℝ :=
  (∫ x, a x ∂μ) + 2 * c * (∫ x, ℓ (x 0) * f (x 1) ∂ν) +
    3 / 4 * c * (1 + ξ) * (∫ x, f (x 0) * f (x 1) * x 2 ∂ν)

theorem faceWeight_pi (c ξ : ℝ) (a ℓ f : ℝ → ℝ) :
    faceWeight μ (Measure.pi (fun _ : Fin 5 => μ)) c ξ a ℓ f = iidFaceWeight μ c ξ a ℓ f := by
  unfold faceWeight iidFaceWeight
  rw [pi_two μ (show (0 : Fin 5) ≠ 1 by decide) ℓ f,
    pi_three μ (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) f f (fun x => x)]
  ring

omit [IsProbabilityMeasure μ] in
open scoped MatrixOrder in
private theorem exchangeable_kernel (faces : ExchangeableFaces μ ν) (ht : FaceGrid t)
    {K : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ} (hK : K.PosSemidef) :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ i j, i ≠ j → gridMean t ν (fun u => K (u i) (u j)) = r := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hK.nonneg
  let b := fun s => piecewiseLinear t (B s)
  refine ⟨∑ s, ∫ x, b s (x 0) * b s (x 1) ∂ν,
    sum_nonneg fun s _ => faces.pair_nonneg _ (ht.continuousOn (B s)), ?_⟩
  intro i j hij
  simp only [star_eq_conjTranspose, Matrix.mul_apply, conjTranspose_apply, star_trivial,
    mean_sum]
  refine sum_congr rfl fun s _ => ?_
  exact (gridMean_two ht faces.support hij (B s) (B s)).trans
    (faces.pair _ _ (ht.continuousOn _) (ht.continuousOn _) i j hij)

/-- Lemma on the finite test for the actual exchangeable face law. The Gram decomposition
uses pair positivity only for interpolated rows of a square root of the knot matrix. -/
theorem exchangeable_knots_lower (w : FaceData (m + 2)) (ht : FaceGrid w.knots)
    (law : CliqueFaceLaw μ w.target) (faces : ExchangeableFaces μ ν)
    (ha : 0 ≤ (w.alpha : ℝ) / w.D) (hk : w.kernel.PosSemidef) {δ : ℝ}
    (hδ : ∀ x, (∀ i, x i ∈ Set.Icc (-2 : ℝ) 2) → δ ≤ w.form x) :
    δ ≤ faceWeight μ ν w.target (w.g / (w.D : ℝ)) w.adjAInterp w.hInterp w.fInterp := by
  obtain ⟨r, hr, he⟩ := exchangeable_kernel faces ht hk
  have h := form_integral_lower w ht faces.support hδ
  rw [w.mean_form ht faces.support _ _ _ r _
    (faces.marginal _ (ht.continuousOn w.adjustedA))
    (faces.marginal (fun x => x) continuousOn_id)
    (faces.pair w.hInterp w.fInterp (ht.continuousOn _) (ht.continuousOn _))
    he (faces.triple w.fInterp (ht.continuousOn _))] at h
  unfold faceWeight
  linarith only [h, hr, mul_nonneg ha (sub_nonneg.mpr law.mean)]

theorem CliqueFaceLaw.pi {c : ℝ} (law : CliqueFaceLaw μ c) :
    ExchangeableFaces μ (Measure.pi (fun _ : Fin 5 => μ)) where
  support := pi_support law.support
  marginal a ha i := integral_comp_eval (μ := fun _ : Fin 5 => μ) (i := i)
    (integrable_of_compact_ae isCompact_Icc law.support ha).aestronglyMeasurable
  pair a b _ _ i j hij := by
    rw [pi_two μ hij a b, pi_two μ (show (0 : Fin 5) ≠ 1 by decide) a b]
  triple f _ i j k hij hik hjk := by
    rw [pi_three μ hij hik hjk (fun x => x) f f,
      pi_three μ (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) f f (fun x => x)]
    ring
  pair_nonneg a _ := by
    rw [pi_two μ (show (0 : Fin 5) ≠ 1 by decide) a a]
    exact mul_self_nonneg _

/-! ## The state calculation -/

variable {E : Type*} [Ring E] [Algebra ℝ E] {c : ℝ}

/-- Continuous functional calculus on the vertex support. -/
abbrev VertexAlgebra := C(Set.Icc (-2 : ℝ) 2, ℝ)

@[expose] def vertexFn (a : ℝ → ℝ) (ha : ContinuousOn a (Set.Icc (-2 : ℝ) 2)) :
    VertexAlgebra :=
  ⟨fun t => a t, continuousOn_iff_continuous_domRestrict.mp ha⟩

/-- The three identities of the five-face theorem, restricted to the two middle
letters $B_0$ and $B_{b'}$ used here. Only linearity of the state is needed. -/
structure FaceIdentities (μ : Measure ℝ) (ν : Measure (Fin 5 → ℝ)) (c : ℝ)
    (ρ : E →ₗ[ℝ] ℝ) (Z : VertexAlgebra →ₐ[ℝ] E) (X B₀ B : E) : Prop where
  vertex : ∀ (a : ℝ → ℝ) ha, ρ (Z (vertexFn a ha)) = ∫ x, a x ∂μ
  edge : ∀ (a b : ℝ → ℝ) ha hb,
    ρ (Z (vertexFn a ha) * X * Z (vertexFn b hb)) =
      c * ∫ x, a (x 0) * b (x 1) ∂ν
  marked : ∀ Y, Y = B₀ ∨ Y = B → ∀ (a b : ℝ → ℝ) ha hb,
    ρ (Z (vertexFn a ha) * Y * Z (vertexFn b hb)) =
      3 / 4 * c * ∫ x, a (x 0) * b (x 1) * x 2 ∂ν

/-- Vertex functions in the matrix $G$. -/
structure FaceTest where
  a : ℝ → ℝ
  ℓ : ℝ → ℝ
  f : ℝ → ℝ
  ha : ContinuousOn a (Set.Icc (-2 : ℝ) 2)
  hℓ : ContinuousOn ℓ (Set.Icc (-2 : ℝ) 2)
  hf : ContinuousOn f (Set.Icc (-2 : ℝ) 2)
  pos : ∀ x ∈ Set.Icc (-2 : ℝ) 2, 0 < f x

namespace FaceTest

variable (p : FaceTest)

/-- Nonconstant part of the top left entry of $G$. -/
@[expose] def diagonal : VertexAlgebra :=
  vertexFn (fun x => p.a x / p.f x ^ 2)
    (p.ha.div (p.hf.pow 2) fun x hx => pow_ne_zero _ (p.pos x hx).ne')

/-- Nonconstant part of the off-diagonal entry of $G$. -/
@[expose] def offDiag : VertexAlgebra :=
  vertexFn (fun x => p.ℓ x / p.f x) (p.hℓ.div p.hf fun x hx => (p.pos x hx).ne')

/-- Expand the row $(I,X)$ against $G$ and its transpose, then subtract
$A=zI-B-λX$. The expression is sandwiched by $f(Z)$. -/
@[expose] def sandwich (Z : VertexAlgebra →ₐ[ℝ] E) (X B : E) (z lam ξ : ℝ) : E :=
  let F := Z (vertexFn p.f p.hf)
  let G₀₀ := (z - ξ / 4) • (1 : E) + Z p.diagonal
  let G₀₁ := Z p.offDiag - (lam / 2) • (1 : E)
  let A := z • (1 : E) - B - lam • X
  F * (G₀₀ + G₀₁ * X + X * G₀₁ + X * (ξ • (1 : E)) * X - A) * F

private theorem reduce (Z : VertexAlgebra →ₐ[ℝ] E) (X B₀ B : E) (z lam ξ : ℝ)
    (hX : X * X = (1 / 4 : ℝ) • (1 : E) + B₀) :
    let F := Z (vertexFn p.f p.hf)
    let L := Z (vertexFn p.ℓ p.hℓ)
    p.sandwich Z X B z lam ξ =
      Z (vertexFn p.a p.ha) + L * X * F + F * X * L + ξ • (F * B₀ * F) + F * B * F := by
  let F := Z (vertexFn p.f p.hf)
  let L := Z (vertexFn p.ℓ p.hℓ)
  have hd : F * Z p.diagonal * F = Z (vertexFn p.a p.ha) := by
    unfold F
    rw [← map_mul, ← map_mul]
    congr 1
    ext x
    change p.f x * (p.a x / p.f x ^ 2) * p.f x = p.a x
    field_simp [(p.pos x x.property).ne']
  have hl : F * Z p.offDiag = L := by
    unfold F L
    rw [← map_mul]
    congr 1
    ext x
    change p.f x * (p.ℓ x / p.f x) = p.ℓ x
    field_simp [(p.pos x x.property).ne']
  have hr : Z p.offDiag * F = L := by
    rw [← hl]
    unfold F
    rw [← map_mul, ← map_mul, mul_comm]
  have hrow :
      (z - ξ / 4) • (1 : E) + Z p.diagonal +
        (Z p.offDiag - (lam / 2) • (1 : E)) * X +
        X * (Z p.offDiag - (lam / 2) • (1 : E)) + X * (ξ • (1 : E)) * X -
        (z • (1 : E) - B - lam • X) =
      Z p.diagonal + Z p.offDiag * X + X * Z p.offDiag + ξ • B₀ + B := by
    simp only [sub_mul, mul_sub, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, hX]
    match_scalars <;> ring
  dsimp only [sandwich]
  rw [hrow]
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, ← mul_assoc]
  rw [hd, hl, mul_assoc (F * X) (Z p.offDiag) F, hr]

end FaceTest

omit [IsProbabilityMeasure μ] in
/-- The single joint expectation in equation (weight). -/
theorem faceWeight_eq_integral (p : FaceTest) (faces : ExchangeableFaces μ ν) (c ξ : ℝ) :
    faceWeight μ ν c ξ p.a p.ℓ p.f =
      ∫ x, p.a (x 0) + 2 * c * (p.ℓ (x 0) * p.f (x 1)) +
        3 / 4 * c * (1 + ξ) * (p.f (x 0) * p.f (x 1) * x 2) ∂ν := by
  let S := Set.univ.pi (fun _ : Fin 5 => Set.Icc (-2 : ℝ) 2)
  have hc : IsCompact S := isCompact_univ_pi fun _ => isCompact_Icc
  have hs : ∀ᵐ x ∂ν, x ∈ S := faces.support.mono fun _ hx i _ => hx i
  have h (a : ℝ → ℝ) (ha : ContinuousOn a (Set.Icc (-2 : ℝ) 2)) (i : Fin 5) :
      ContinuousOn (fun x => a (x i)) S :=
    ha.comp (continuous_apply i).continuousOn fun _ hx => hx i (Set.mem_univ _)
  have ha := integrable_of_compact_ae hc hs (h _ p.ha 0)
  have hb : Integrable (fun x => p.ℓ (x 0) * p.f (x 1)) ν :=
    integrable_of_compact_ae hc hs ((h _ p.hℓ 0).mul (h _ p.hf 1))
  have hd : Integrable (fun x => p.f (x 0) * p.f (x 1) * x 2) ν :=
    integrable_of_compact_ae hc hs
      (((h _ p.hf 0).mul (h _ p.hf 1)).mul (continuous_apply 2).continuousOn)
  have hab : Integrable (fun x => p.a (x 0) + 2 * c * (p.ℓ (x 0) * p.f (x 1))) ν :=
    ha.add (hb.const_mul (2 * c))
  rw [integral_add hab (hd.const_mul _),
    integral_add ha (hb.const_mul _), integral_const_mul, integral_const_mul,
    faces.marginal _ p.ha 0]
  rfl

variable {ρ : E →ₗ[ℝ] ℝ} {Z : VertexAlgebra →ₐ[ℝ] E} {X B₀ B : E}
  {z lam ξ : ℝ}

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
/-- Exact signed evaluation of the sandwich. Exchangeability makes the two edge
terms equal even though the state need not be tracial. -/
theorem face_sandwich_eq (p : FaceTest) (faces : ExchangeableFaces μ ν)
    (hρ : FaceIdentities μ ν c ρ Z X B₀ B) (hX : X * X = (1 / 4 : ℝ) • (1 : E) + B₀)
    (z lam ξ : ℝ) :
    ρ (p.sandwich Z X B z lam ξ) = faceWeight μ ν c ξ p.a p.ℓ p.f := by
  have hswap : (∫ x, p.f (x 0) * p.ℓ (x 1) ∂ν) = ∫ x, p.ℓ (x 0) * p.f (x 1) ∂ν := by
    rw [← faces.pair p.ℓ p.f p.hℓ p.hf 1 0 (by decide)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ => mul_comm _ _)
  rw [p.reduce Z X B₀ B z lam ξ hX]
  simp only [map_add, map_smul, smul_eq_mul, hρ.vertex, hρ.edge,
    hρ.marked B₀ (.inl rfl), hρ.marked B (.inr rfl), hswap, faceWeight]
  ring

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
/-- Nonnegativity of `faceWeight` is equivalent to nonnegativity of the state on `p.sandwich`;
for `eq:weight` on the negated projection slack, see `eq_weight`. -/
theorem faceWeight_nonneg_iff (p : FaceTest) (faces : ExchangeableFaces μ ν)
    (hρ : FaceIdentities μ ν c ρ Z X B₀ B) (hX : X * X = (1 / 4 : ℝ) • (1 : E) + B₀)
    (z lam ξ : ℝ) :
    0 ≤ faceWeight μ ν c ξ p.a p.ℓ p.f ↔ 0 ≤ ρ (p.sandwich Z X B z lam ξ) := by
  rw [face_sandwich_eq p faces hρ hX]

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
/-- Equation (weight) from positivity for the projection slack $A-F₀GF₀^*$. -/
theorem eq_weight (p : FaceTest) (faces : ExchangeableFaces μ ν)
    (hρ : FaceIdentities μ ν c ρ Z X B₀ B) (hX : X * X = (1 / 4 : ℝ) • (1 : E) + B₀)
    (hpos : 0 ≤ ρ (-p.sandwich Z X B z lam ξ)) :
    faceWeight μ ν c ξ p.a p.ℓ p.f ≤ 0 := by
  rwa [map_neg, face_sandwich_eq p faces hρ hX, neg_nonneg] at hpos

theorem CliqueFaceLaw.iid_weight (law : CliqueFaceLaw μ c) (p : FaceTest)
    (hρ : FaceIdentities μ (Measure.pi (fun _ : Fin 5 => μ)) c ρ Z X B₀ B)
    (hX : X * X = (1 / 4 : ℝ) • (1 : E) + B₀)
    (hpos : 0 ≤ ρ (-p.sandwich Z X B z lam ξ)) :
    iidFaceWeight μ c ξ p.a p.ℓ p.f ≤ 0 := by
  rw [← faceWeight_pi]
  exact eq_weight p law.pi hρ hX hpos

/-- The continuous test encoded by a certificate with a positive affine weight. -/
@[expose] def FaceData.test (w : FaceData (m + 2)) (ht : FaceGrid w.knots)
    (hp : ∀ x ∈ Set.Icc (-2 : ℝ) 2, 0 < w.weight x) : FaceTest where
  a := w.adjAInterp
  ℓ := w.hInterp
  f := w.fInterp
  ha := ht.continuousOn _
  hℓ := ht.continuousOn _
  hf := ht.continuousOn _
  pos x hx := by rw [w.fInterp_eq ht hx]; exact hp x hx

/-- The independent and dependent cases both use the same two tests. -/
@[expose] def weightedFaceTest : FaceTest :=
  weightedData.test weighted_grid fun _ hx => weighted_weight_pos hx.1

@[expose] def semiweightFaceTest : FaceTest :=
  semiweightData.test semiweight_grid fun _ hx => semiweight_weight_pos hx.1

/-- Row 9 for the joint law of the five lifted faces. -/
theorem weighted_exchangeable_contradiction (law : CliqueFaceLaw μ (65785 / 100000))
    (faces : ExchangeableFaces μ ν)
    (h : faceWeight μ ν (65785 / 100000) (weightedData.g / (weightedData.D : ℝ))
      weightedData.adjAInterp weightedData.hInterp weightedData.fInterp ≤ 0) : False := by
  rw [← weighted_target] at law h
  have hl := exchangeable_knots_lower weightedData weighted_grid law faces
    weighted_signs.2 weighted_K_posDef.posSemidef (fun x hx => (weighted_fiveFace_gt x hx).le)
  exact (by norm_num : (0 : ℝ) < 3875 / 100000000).not_ge (hl.trans h)

/-- Row 11 for the joint law of the five semicircular faces. -/
theorem semiweight_exchangeable_contradiction (law : CliqueFaceLaw μ (63299 / 100000))
    (faces : ExchangeableFaces μ ν)
    (h : faceWeight μ ν (63299 / 100000) (semiweightData.g / (semiweightData.D : ℝ))
      semiweightData.adjAInterp semiweightData.hInterp semiweightData.fInterp ≤ 0) : False := by
  rw [← semiweight_target] at law h
  have hl := exchangeable_knots_lower semiweightData semiweight_grid law faces
    semiweight_signs.2 semiweight_K_posDef.posSemidef
    (fun x hx => (semiweight_fiveFace_gt x hx).le)
  exact (by norm_num : (0 : ℝ) < 1236 / 10000000).not_ge (hl.trans h)

/-- Row 9 directly from the face identities and the signed projection test. -/
theorem weighted_projection_contradiction (law : CliqueFaceLaw μ (65785 / 100000))
    (faces : ExchangeableFaces μ ν) (hρ : FaceIdentities μ ν (65785 / 100000) ρ Z X B₀ B)
    (hX : X * X = (1 / 4 : ℝ) • (1 : E) + B₀)
    (hpos : 0 ≤ ρ (-weightedFaceTest.sandwich Z X B z lam
      (weightedData.g / (weightedData.D : ℝ)))) : False :=
  weighted_exchangeable_contradiction law faces (eq_weight weightedFaceTest faces hρ hX hpos)

/-- Row 11 directly from the face identities and the signed projection test. -/
theorem semiweight_projection_contradiction (law : CliqueFaceLaw μ (63299 / 100000))
    (faces : ExchangeableFaces μ ν) (hρ : FaceIdentities μ ν (63299 / 100000) ρ Z X B₀ B)
    (hX : X * X = (1 / 4 : ℝ) • (1 : E) + B₀)
    (hpos : 0 ≤ ρ (-semiweightFaceTest.sandwich Z X B z lam
      (semiweightData.g / (semiweightData.D : ℝ)))) : False :=
  semiweight_exchangeable_contradiction law faces (eq_weight semiweightFaceTest faces hρ hX hpos)

end

end Paley.Tree
