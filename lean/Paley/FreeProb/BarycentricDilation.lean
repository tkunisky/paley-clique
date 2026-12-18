/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.FreeProb.UCPFreeProduct
public import Paley.Tree.CliqueStateFaces
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Barycentric dilation

Linear interpolation, polynomial Markov kernels, a two-factor Boca dilation
and the normalized trace inequality used in the dilation lemma.

* `Barycentric.common_degree` supplies the degree in `Barycentric.Stage`.
 `Stage.kernel_uniform` and `Stage.coord_sup` give the two uniform limits.
* `Boca.povmUCP` works for arbitrary positive partitions of the identity.
 `Boca.polynomial_kraus` supplies Kraus operators for the finite spectral application.
* `Boca.boca` packages the two representations, isometric inclusion, compression
 identities and alternating product formula. For direct use of the operators,
 `Boca.wordTower` constructs the word space from pointed Hilbert bases.
* `trace_jensen_shift` allows the source of the compression to be infinite-dimensional.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.FreeProb

open Paley.Tree ContinuousLinearMap
open scoped RealInnerProductSpace

section Jensen

open Matrix

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {d : ℕ} (Φ : UCP2 H (EuclideanSpace ℝ (Fin d)))

private theorem trace_coords (T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    (coords d T).trace = LinearMap.trace ℝ _ T.toLinearMap := by
  have h := Matrix.trace_toLin_eq (coords d T) (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  rw [← toEuclideanLin_eq_toLin_orthonormal, ← coe_toEuclideanCLM_eq_toEuclideanLin,
    coords, StarAlgEquiv.apply_symm_apply] at h
  exact h.symm

/-- Jensen on the vector states of an output eigenbasis. The source may be infinite. -/
theorem trace_jensen {B : H →L[ℝ] H} (hB : B.IsPositive) (k : ℕ) :
    Frame.τ (Φ.matrix B ^ k) ≤ Frame.τ (Φ.matrix (B ^ k)) := by
  let h := (Φ.map_positive hB).isSelfAdjoint.isSymmetric
  let b := h.eigenvectorBasis rfl
  change (coords d (Φ B) ^ k).trace / d ≤ (coords d (Φ (B ^ k))).trace / d
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← map_pow, trace_coords, trace_coords, LinearMap.trace_eq_sum_inner _ b,
    LinearMap.trace_eq_sum_inner _ b]
  refine Finset.sum_le_sum fun i _ => ?_
  let ρ : (H →L[ℝ] H) →ₗ[ℝ] ℝ :=
    { toFun := fun T => ⟪b i, Φ T (b i)⟫
      map_add' := by intros; simp [inner_add_right]
      map_smul' := by intros; simp [real_inner_smul_right] }
  have hu : ⟪b i, b i⟫ = 1 := by rw [real_inner_self_eq_norm_sq, b.norm_eq_one, one_pow]
  have hu' : ρ 1 = 1 := by change ⟪b i, Φ 1 (b i)⟫ = 1; rw [Φ.unital, one_apply_eq_self, hu]
  have hj := moment_jensen ρ hu' (fun _ ht => (Φ.map_positive ht).inner_nonneg_right _) hB k
  let r := h.eigenvalues rfl i
  have he : Φ B (b i) = r • b i := h.apply_eigenvectorBasis rfl i
  have hk : (Φ B ^ k) (b i) = r ^ k • b i := by
    clear hj
    induction k with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, map_smul, he, smul_smul, pow_succ]
  have hr : ρ B = r := by
    change ⟪b i, Φ B (b i)⟫ = r
    rw [he, real_inner_smul_right, hu, mul_one]
  rw [hr] at hj
  change ⟪b i, (Φ B ^ k) (b i)⟫ ≤ ρ (B ^ k)
  rwa [hk, real_inner_smul_right, hu, mul_one]

theorem trace_jensen_shift {Y : H →L[ℝ] H} {M : ℝ}
    (hp : (M • (1 : H →L[ℝ] H) + Y).IsPositive) (k : ℕ) :
    Frame.τ ((M • (1 : Frame.Mat d) + Φ.matrix Y) ^ k) ≤
      Frame.τ (Φ.matrix ((M • (1 : H →L[ℝ] H) + Y) ^ k)) := by
  have h : Φ.matrix 1 = 1 := by change coords d (Φ 1) = 1; rw [Φ.unital, map_one]
  simpa only [map_add, map_smul, h] using trace_jensen Φ hp k

/-- Matrix-input form of the shifted trace inequality, allowing rectangular maps
between matrix algebras of different sizes. -/
theorem trace_jensen_matrix {m : ℕ}
    (Ψ : UCP2 (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin d)))
    {Y : Frame.Mat m} {M : ℝ} (hp : (M • (1 : Frame.Mat m) + Y).PosSemidef) (k : ℕ) :
    Frame.τ ((M • (1 : Frame.Mat d) + Ψ.matrix ((coords m).symm Y)) ^ k) ≤
      Frame.τ (Ψ.matrix ((coords m).symm ((M • (1 : Frame.Mat m) + Y) ^ k))) := by
  have h := (coords_positive ((coords m).symm (M • (1 : Frame.Mat m) + Y))).mp
    (by rw [StarAlgEquiv.apply_symm_apply]; exact hp)
  rw [map_add, map_smul, map_one] at h
  rw [map_pow, map_add, map_smul, map_one]
  exact trace_jensen_shift Ψ h k

end Jensen

namespace Barycentric

open Finset Filter Topology

variable {n : ℕ} {R : ℝ} {s : Fin (n + 2) → ℝ}

/-- Mesh with both endpoints and reflection symmetry. -/
structure Grid (R : ℝ) (s : Fin (n + 2) → ℝ) : Prop where
  mono : StrictMono s
  left : s 0 = -R
  right : s (Fin.last _) = R
  rev : ∀ i, s i.rev = -s i

abbrev Domain (R : ℝ) := Set.Icc (-R) R

def hat (s : Fin (n + 2) → ℝ) := faceHat s

def mesh (s : Fin (n + 2) → ℝ) :=
  univ.sup' univ_nonempty fun i : Fin (n + 1) => s i.succ - s i.castSucc

variable (G : Grid R s)

include G

theorem Grid.cell (x : Domain R) :
    ∃ (i : Fin (n + 1)) (t : ℝ), 0 ≤ t ∧ t ≤ 1 ∧
      x.val = (1 - t) * s i.castSucc + t * s i.succ :=
  exists_knot_convex s (fun i => G.mono.monotone (Fin.castSucc_le_succ i))
    (G.left.trans_le x.property.1) (x.property.2.trans_eq G.right.symm)

theorem Grid.mem (i : Fin (n + 2)) : s i ∈ Domain R :=
  ⟨G.left.symm.trans_le (G.mono.monotone (Fin.zero_le i)),
    (G.mono.monotone (Fin.le_last i)).trans_eq G.right⟩

theorem hat_nonneg (i : Fin (n + 2)) (x : Domain R) : 0 ≤ hat s i x := by
  obtain ⟨j, t, ht, hu, he⟩ := G.cell x
  rw [he, hat, faceHat, piecewiseLinear_affine _ G.mono j ht hu]
  have := sub_nonneg.mpr hu
  split_ifs <;> positivity

theorem hat_sum (x : Domain R) : ∑ i, hat s i x = 1 := by
  obtain ⟨j, t, ht, hu, he⟩ := G.cell x
  simp [he, hat, faceHat, piecewiseLinear_affine _ G.mono j ht hu, sum_add_distrib]

theorem hat_coord (x : Domain R) : ∑ i, s i * hat s i x = x.val := by
  obtain ⟨j, t, ht, hu, he⟩ := G.cell x
  simp only [he, hat, faceHat, piecewiseLinear_affine _ G.mono j ht hu]
  simp [mul_add, sum_add_distrib, mul_comm]

theorem hat_rev (i : Fin (n + 2)) (x : Domain R) : hat s i.rev (-x.val) = hat s i x := by
  obtain ⟨j, t, ht, hu, he⟩ := G.cell x
  have hr : -x.val = (1 - (1 - t)) * s j.rev.castSucc + (1 - t) * s j.rev.succ := by
    rw [← Fin.rev_succ, ← Fin.rev_castSucc, G.rev, G.rev, he]
    ring
  rw [hr, he, hat, faceHat, faceHat,
    piecewiseLinear_affine _ G.mono j.rev (sub_nonneg.mpr hu) (by linarith),
    piecewiseLinear_affine _ G.mono j ht hu]
  simp [← Fin.rev_succ, ← Fin.rev_castSucc, add_comm]

theorem hat_continuous (i : Fin (n + 2)) :
    Continuous fun x : Domain R => hat s i x := by
  apply (continuousOn_iff_continuous_domRestrict (s := Domain R) (f := hat s i)).mp
  let S := fun j : Fin (n + 1) => Set.Icc (s j.castSucc) (s j.succ)
  refine ((locallyFinite_of_finite S).continuousOn_iUnion (fun _ => isClosed_Icc)
    (g := hat s i) ?_).mono ?_
  · intro j
    let v := fun k => if k = i then (1 : ℝ) else 0
    have h : Continuous (cellLine s v j) := by unfold cellLine; fun_prop
    exact h.continuousOn.congr fun _ hx => piecewiseLinear_on_cell v G.mono j hx
  · intro x hx
    obtain ⟨j, t, ht, hu, he⟩ := G.cell ⟨x, hx⟩
    change x = _ at he
    have hd := sub_nonneg.mpr (G.mono.monotone (Fin.castSucc_le_succ j))
    exact Set.mem_iUnion.mpr ⟨j, by
      constructor <;> linarith only [he, mul_nonneg ht hd, mul_nonneg (sub_nonneg.mpr hu) hd]⟩

omit G

def oscillation (f : C(Domain R, ℝ)) (δ : ℝ) :=
  sSup (insert 0 {r : ℝ | ∃ x y, dist x y ≤ δ ∧ r = |f x - f y|})

theorem oscillation_le {f : C(Domain R, ℝ)} {δ ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ x y, dist x y ≤ δ → |f x - f y| ≤ ε) : oscillation f δ ≤ ε := by
  apply csSup_le (Set.insert_nonempty ..)
  rintro r (rfl | ⟨x, y, hxy, rfl⟩)
  · exact hε
  · exact h x y hxy

theorem le_oscillation (f : C(Domain R, ℝ)) {x y : Domain R} {δ : ℝ} (h : dist x y ≤ δ) :
    |f x - f y| ≤ oscillation f δ := by
  refine le_csSup ⟨‖f‖ + ‖f‖, ?_⟩ (Or.inr ⟨x, y, h, rfl⟩)
  rintro r (rfl | ⟨u, v, _, rfl⟩)
  · positivity
  · rw [← Real.norm_eq_abs]
    exact (norm_sub_le ..).trans (add_le_add (f.norm_coe_le_norm u) (f.norm_coe_le_norm v))

def Grid.node (G : Grid R s) (i : Fin (n + 2)) : Domain R := ⟨s i, G.mem i⟩

theorem interpolation (G : Grid R s) (f : C(Domain R, ℝ)) (x : Domain R) :
    |f x - ∑ i, f (G.node i) * hat s i x| ≤ oscillation f (mesh s) := by
  obtain ⟨j, t, ht, hu, he⟩ := G.cell x
  have hd := sub_nonneg.mpr (G.mono.monotone (Fin.castSucc_le_succ j))
  have hm : s j.succ - s j.castSucc ≤ mesh s :=
    le_sup' (f := fun i : Fin (n + 1) => s i.succ - s i.castSucc) (mem_univ j)
  have h₁ := mul_nonneg ht hd
  have h₂ := mul_nonneg (sub_nonneg.mpr hu) hd
  have a : dist x (G.node j.castSucc) ≤ mesh s := by
    change dist x.val (s j.castSucc) ≤ _
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith
  have b : dist x (G.node j.succ) ≤ mesh s := by
    change dist x.val (s j.succ) ≤ _
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith
  simp only [he, hat, faceHat, piecewiseLinear_affine _ G.mono j ht hu]
  simp only [mul_add, sum_add_distrib, mul_ite, mul_one, mul_zero, sum_ite_eq,
    mem_univ, ite_true]
  have ha := abs_le.mp (le_oscillation f a)
  have hb := abs_le.mp (le_oscillation f b)
  rw [abs_le]
  constructor <;> linarith only [mul_le_mul_of_nonneg_left ha.1 (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_left ha.2 (sub_nonneg.mpr hu), mul_le_mul_of_nonneg_left hb.1 ht,
    mul_le_mul_of_nonneg_left hb.2 ht]

open Polynomial

def reflect (x : Domain R) : Domain R :=
  ⟨-x.val, neg_le_neg x.property.2, neg_le.mp (by simpa using x.property.1)⟩

def flip : C(Domain R, ℝ) →ₗ[ℝ] C(Domain R, ℝ) where
  toFun f := ⟨fun x => f (reflect x), f.continuous.comp (by unfold reflect; fun_prop)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem reflect_twice (x : Domain R) : reflect (reflect x) = x := Subtype.ext (neg_neg _)

def stretch (hR : 0 < R) : C(unitInterval, Domain R) where
  toFun x := ⟨2 * R * x.val - R, by
    constructor <;> nlinarith [x.property.1, x.property.2]⟩
  continuous_toFun := by fun_prop

def shrink (hR : 0 < R) (x : Domain R) : unitInterval :=
  ⟨(x.val + R) / (2 * R), div_nonneg (by linarith [x.property.1]) (by positivity),
    (div_le_one (by positivity : 0 < 2 * R)).mpr (by linarith [x.property.2])⟩

def affine (R : ℝ) : ℝ[X] := (X + C R) * C (2 * R)⁻¹

def raw (hR : 0 < R) (N : ℕ) : C(Domain R, ℝ) →ₗ[ℝ] ℝ[X] where
  toFun g := ∑ k : Fin (N + 1), g (stretch hR (bernstein.z k)) •
    (bernsteinPolynomial ℝ N k).comp (affine R)
  map_add' _ _ := by simp [add_smul, sum_add_distrib]
  map_smul' _ _ := by simp [Finset.smul_sum, mul_smul]

variable (hR : 0 < R)

theorem raw_one (N : ℕ) : raw hR N 1 = 1 := by
  simp only [raw, LinearMap.coe_mk, AddHom.coe_mk, one_apply, one_smul,
    ← Polynomial.sum_comp]
  rw [← Finset.sum_range, bernsteinPolynomial.sum, one_comp]

theorem raw_eval (N : ℕ) (g : C(Domain R, ℝ)) (x : Domain R) :
    (raw hR N g).eval x.val = bernsteinApproximation N (g.comp (stretch hR)) (shrink hR x) := by
  rw [bernsteinApproximation.apply]
  simp only [raw, LinearMap.coe_mk, AddHom.coe_mk, eval_finsetSum, eval_smul,
    eval_comp, affine, eval_mul, eval_add, eval_X, eval_C, ← div_eq_mul_inv,
    ContinuousMap.comp_apply, smul_eq_mul]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem raw_degree (N : ℕ) (g : C(Domain R, ℝ)) : (raw hR N g).natDegree ≤ N := by
  have ha : (affine R).natDegree ≤ 1 := by
    refine natDegree_mul_le.trans ?_
    simp only [natDegree_C, add_zero]
    exact (natDegree_add_le _ _).trans (by simp)
  apply natDegree_sum_le_of_forall_le
  intro k _
  refine (natDegree_smul_le _ _).trans ?_
  rw [natDegree_comp]
  refine (Nat.mul_le_mul (show (bernsteinPolynomial ℝ N k).natDegree ≤ N from ?_) ha).trans
    (Nat.mul_one _).le
  unfold bernsteinPolynomial
  refine natDegree_mul_le.trans ?_
  have h : (1 - X : ℝ[X]).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
  have := k.isLt
  have h' := natDegree_mul_le (p := (↑(N.choose k) : ℝ[X])) (q := X ^ k.val)
  simp only [natDegree_pow, natDegree_X, mul_one, natDegree_natCast, zero_add] at *
  exact (Nat.add_le_add h' (Nat.mul_le_mul_left _ h)).trans (by omega)

theorem raw_uniform (g : C(Domain R, ℝ)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N in atTop, ∀ x : Domain R, |(raw hR N g).eval x.val - g x| < ε := by
  filter_upwards [Metric.tendsto_nhds.mp
    (bernsteinApproximation_uniform (g.comp (stretch hR))) ε he] with N h x
  have hx : stretch hR (shrink hR x) = x := by
    ext
    change 2 * R * ((x.val + R) / (2 * R)) - R = x.val
    field_simp
    ring
  have hd := (ContinuousMap.dist_apply_le_dist (shrink hR x)).trans_lt h
  rw [Real.dist_eq, ContinuousMap.comp_apply, hx] at hd
  rwa [raw_eval]

variable [hpos : Fact (0 < R)]

/-- Bernstein approximation in affine coordinates, averaged over the two orientations.
This convention also gives a symmetric operator at degree zero. -/
def bernsteinIcc (R : ℝ) [h : Fact (0 < R)] (N : ℕ) :
    C(Domain R, ℝ) →ₗ[ℝ] ℝ[X] where
  toFun g := (2⁻¹ : ℝ) • (raw h.out N g + (raw h.out N (flip g)).comp (-X))
  map_add' _ _ := by simp only [map_add, Polynomial.add_comp, smul_add]; abel
  map_smul' _ _ := by simp only [map_smul, Polynomial.smul_comp, smul_add, RingHom.id_apply,
    smul_comm (2⁻¹ : ℝ)]

variable (N : ℕ)

theorem bernsteinIcc_one : bernsteinIcc R N 1 = 1 := by
  have hf : flip (R := R) 1 = 1 := rfl
  simp only [bernsteinIcc, LinearMap.coe_mk, AddHom.coe_mk, raw_one, hf, one_comp]
  rw [← two_smul ℝ, inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]

theorem bernsteinIcc_eval (g : C(Domain R, ℝ)) (t : ℝ) :
    (bernsteinIcc R N g).eval t =
      ((raw hpos.out N g).eval t + (raw hpos.out N (flip g)).eval (-t)) / 2 := by
  simp [bernsteinIcc, eval_smul, eval_comp, div_eq_mul_inv, mul_comm, mul_add]

theorem bernsteinIcc_reflect (g : C(Domain R, ℝ)) (t : ℝ) :
    (bernsteinIcc R N (flip g)).eval t = (bernsteinIcc R N g).eval (-t) := by
  have h : flip (flip g) = g := by
    ext x
    exact congrArg g (reflect_twice x)
  rw [bernsteinIcc_eval, bernsteinIcc_eval, h, neg_neg, add_comm]

theorem bernsteinIcc_nonneg {g : C(Domain R, ℝ)} (hg : ∀ x, 0 ≤ g x) (x : Domain R) :
    0 ≤ (bernsteinIcc R N g).eval x.val := by
  have aux (f : C(Domain R, ℝ)) (hf : ∀ x, 0 ≤ f x) (y : Domain R) :
      0 ≤ (raw hpos.out N f).eval y.val := by
    rw [raw_eval, bernsteinApproximation.apply]
    exact sum_nonneg fun k _ => mul_nonneg bernstein_nonneg (hf _)
  rw [bernsteinIcc_eval]
  exact div_nonneg (add_nonneg (aux g hg x) (aux (flip g) (fun y => hg (reflect y))
    (reflect x))) (by norm_num)

theorem bernsteinIcc_degree (g : C(Domain R, ℝ)) : (bernsteinIcc R N g).natDegree ≤ N := by
  refine (natDegree_smul_le _ _).trans ((natDegree_add_le _ _).trans (max_le
    (raw_degree hpos.out N g) ?_))
  rw [natDegree_comp, natDegree_neg, natDegree_X, mul_one]
  exact raw_degree ..

theorem bernsteinIcc_uniform (g : C(Domain R, ℝ)) :
    TendstoUniformly (fun k (x : Domain R) => (bernsteinIcc R k g).eval x.val) g atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε he
  filter_upwards [raw_uniform hpos.out g he, raw_uniform hpos.out (flip g) he] with k hk hf x
  have hb := hf (reflect x)
  change |(raw hpos.out k (flip g)).eval (-x.val) - g (reflect (reflect x))| < ε at hb
  rw [reflect_twice] at hb
  rw [Real.dist_eq, bernsteinIcc_eval, abs_lt]
  constructor <;> linarith [abs_lt.mp (hk x), abs_lt.mp hb]

/-- Simultaneous approximation with one common degree. -/
theorem common_degree {m : ℕ} (b : Fin m → C(Domain R, ℝ)) {h : ℝ} (hh : 0 < h) :
    ∃ k : ℕ, ∀ i (x : Domain R), |(bernsteinIcc R k (b i)).eval x.val - b i x| ≤ h := by
  have aux (i : Fin m) := Metric.tendstoUniformly_iff.mp (bernsteinIcc_uniform (b i)) h hh
  obtain ⟨k, hk⟩ := (Filter.eventually_all.mpr aux).exists
  exact ⟨k, fun i x => by simpa [Real.dist_eq, abs_sub_comm] using (hk i x).le⟩

/-- A continuous finite Markov kernel with the prescribed barycenter. -/
structure Weights (s : Fin (n + 2) → ℝ) (R : ℝ) where
  bary : Fin (n + 2) → C(Domain R, ℝ)
  pos : ∀ i x, 0 ≤ bary i x
  total : ∑ i, bary i = 1
  symmetry : ∀ i, bary i.rev = flip (bary i)
  coord : ∀ x, ∑ i, s i * bary i x = x.val

namespace Weights

variable (w : Weights s R) (h : ℝ)

/-- The reflection average is built into the common Bernstein operator. -/
def p (i : Fin (n + 2)) : ℝ[X] :=
  (1 + ((n + 2 : ℕ) : ℝ) * h)⁻¹ • (bernsteinIcc R N (w.bary i) + C h)

theorem p_degree (i : Fin (n + 2)) : (w.p N h i).natDegree ≤ N :=
  (natDegree_smul_le _ _).trans ((natDegree_add_le _ _).trans
    (max_le (bernsteinIcc_degree ..) (by simp)))

theorem p_rev (i : Fin (n + 2)) (t : ℝ) : (w.p N h i.rev).eval (-t) = (w.p N h i).eval t := by
  simp only [p, w.symmetry, eval_smul, eval_add, eval_C, bernsteinIcc_reflect, neg_neg]

theorem p_nonneg (hh : 0 ≤ h) (i : Fin (n + 2)) (x : Domain R) :
    0 ≤ (w.p N h i).eval x.val := by
  rw [p, eval_smul, smul_eq_mul, eval_add, eval_C]
  exact mul_nonneg (by positivity) (add_nonneg (bernsteinIcc_nonneg N (w.pos i) x) hh)

theorem p_total (hh : 0 ≤ h) : ∑ i, w.p N h i = 1 := by
  unfold p
  rw [← Finset.smul_sum, sum_add_distrib, ← map_sum, w.total, bernsteinIcc_one,
    sum_const, card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
  have he : (1 : ℝ[X]) + ((n + 2 : ℕ) : ℝ) • C h =
      (1 + ((n + 2 : ℕ) : ℝ) * h) • (1 : ℝ[X]) := by
    rw [add_smul, one_smul, mul_smul, ← Polynomial.C_mul' h, mul_one]
  rw [he, inv_smul_smul₀ (by positivity)]

def Fits : Prop :=
  ∀ i (x : Domain R), |(bernsteinIcc R N (w.bary i)).eval x.val - w.bary i x| ≤ h

theorem p_error (hh : 0 ≤ h) (hf : w.Fits N h) (i : Fin (n + 2)) (x : Domain R) :
    |(w.p N h i).eval x.val - w.bary i x| ≤
      2 * h + ((n + 2 : ℕ) : ℝ) * h * (w.p N h i).eval x.val := by
  have he : (1 + ((n + 2 : ℕ) : ℝ) * h) * (w.p N h i).eval x.val =
      (bernsteinIcc R N (w.bary i)).eval x.val + h := by
    rw [p, eval_smul, smul_eq_mul, eval_add, eval_C, mul_inv_cancel_left₀ (by positivity)]
  have hn := mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) (n + 2)) hh)
    (w.p_nonneg N h hh i x)
  rw [abs_le]
  constructor <;> linarith [abs_le.mp (hf i x)]

def apply (v : Fin (n + 2) → ℝ) (x : Domain R) :=
  ∑ i, v i * (w.p N h i).eval x.val

theorem apply_error (hh : 0 ≤ h) (hf : w.Fits N h) {v : Fin (n + 2) → ℝ}
    {B : ℝ} (hb : 0 ≤ B) (hv : ∀ i, |v i| ≤ B) (x : Domain R) :
    |w.apply N h v x - ∑ i, v i * w.bary i x| ≤ 3 * B * (((n + 2 : ℕ) : ℝ) * h) := by
  have ht : ∑ i, (w.p N h i).eval x.val = 1 := by
    rw [← eval_finsetSum, w.p_total N h hh, eval_one]
  unfold apply
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans (le_trans
    (b := ∑ i, B * (2 * h + ((n + 2 : ℕ) : ℝ) * h * (w.p N h i).eval x.val))
    (sum_le_sum fun i _ => ?_) ?_)
  · rw [← mul_sub, abs_mul]
    exact mul_le_mul (hv i) (w.p_error N h hh hf i x) (abs_nonneg _) hb
  · rw [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← mul_sum, ht]
    ring_nf
    exact le_rfl

/-- The knot interpolation kernel itself is a continuous symmetric barycentric kernel. -/
def hats (G : Grid R s) : Weights s R where
  bary i := ⟨fun x => hat s i x.val, hat_continuous G i⟩
  pos := hat_nonneg G
  total := by
    ext x
    rw [_root_.sum_apply]
    exact hat_sum G x
  symmetry i := by
    ext x
    have h := hat_rev G i (reflect x)
    change hat s i.rev (- -x.val) = _ at h
    rw [neg_neg] at h
    exact h
  coord := hat_coord G

end Weights

/-- One stage of the approximation. Both the grid size and degree may vary. -/
structure Stage (R : ℝ) [Fact (0 < R)] where
  size : ℕ
  knots : Fin (size + 2) → ℝ
  grid : Grid R knots
  weights : Weights knots R
  degree : ℕ
  error : ℝ
  nonneg : 0 ≤ error
  fits : weights.Fits degree error

namespace Stage

variable (a : Stage R)

def loss := ((a.size + 2 : ℕ) : ℝ) * a.error

def approx (f : C(Domain R, ℝ)) :=
  a.weights.apply a.degree a.error (fun i => f (a.grid.node i))

def exactSum (f : C(Domain R, ℝ)) (x : Domain R) :=
  ∑ i, f (a.grid.node i) * a.weights.bary i x

theorem bound (f : C(Domain R, ℝ)) (x : Domain R) :
    |a.approx f x - a.exactSum f x| ≤ 3 * ‖f‖ * a.loss :=
  a.weights.apply_error a.degree a.error a.nonneg a.fits (norm_nonneg _)
    (fun i => by rw [← Real.norm_eq_abs]; exact f.norm_coe_le_norm _) x

def coord := a.weights.apply a.degree a.error a.knots

theorem coord_bound (x : Domain R) : |a.coord x - x.val| ≤ 3 * R * a.loss := by
  have h := a.weights.apply_error a.degree a.error a.nonneg a.fits hpos.out.le
    (v := a.knots) (fun i => abs_le.mpr (a.grid.mem i)) x
  rwa [a.weights.coord] at h

variable {a} (u : ℕ → Stage R) (hl : Tendsto (fun k => (u k).loss) atTop (𝓝 0))

include hl

theorem coord_uniform : TendstoUniformly (fun k => (u k).coord) Subtype.val atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε he
  have hh := hl.const_mul (3 * R)
  rw [mul_zero] at hh
  filter_upwards [hh.eventually (gt_mem_nhds he)] with k hk x
  rw [dist_comm, Real.dist_eq]
  exact ((u k).coord_bound x).trans_lt hk

theorem coord_sup :
    Tendsto (fun k => ⨆ x : Domain R, |(u k).coord x - x.val|) atTop (𝓝 0) := by
  let o : Domain R := ⟨0, neg_nonpos.mpr hpos.out.le, hpos.out.le⟩
  let : Nonempty (Domain R) := ⟨o⟩
  have hh := hl.const_mul (3 * R)
  rw [mul_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh ?_ ?_
  · intro k
    have hb : BddAbove (Set.range fun x : Domain R => |(u k).coord x - x.val|) :=
      ⟨3 * R * (u k).loss, by rintro _ ⟨x, rfl⟩; exact (u k).coord_bound x⟩
    exact (abs_nonneg _).trans (le_ciSup hb o)
  · exact fun k => ciSup_le (u k).coord_bound

theorem sum_uniform (f : C(Domain R, ℝ)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k in atTop, ∀ x, |(u k).approx f x - (u k).exactSum f x| < ε := by
  have hh := hl.const_mul (3 * ‖f‖)
  rw [mul_zero] at hh
  filter_upwards [hh.eventually (gt_mem_nhds he)] with k hk x
  exact ((u k).bound f x).trans_lt hk

open MeasureTheory

/-- Each row of the weights is the integral of the hats against the same kernel. -/
theorem kernel_uniform (hm : Tendsto (fun k => mesh (u k).knots) atTop (𝓝 0))
    (J : Domain R → Measure (Domain R)) [∀ x, IsProbabilityMeasure (J x)]
    (hw : ∀ k i x, (u k).weights.bary i x =
      ∫ y : Domain R, hat (u k).knots i y.val ∂J x) (f : C(Domain R, ℝ)) :
    TendstoUniformly (fun k => (u k).approx f) (fun x => ∫ y, f y ∂J x) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε he
  have he' := half_pos he
  obtain ⟨δ, hd, hδ⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) (ε / 2) he'
  filter_upwards [sum_uniform u hl f he', hm.eventually (gt_mem_nhds hd)] with k hk hkm x
  let a := u k
  let F := fun i (y : Domain R) => f (a.grid.node i) * hat a.knots i y.val
  have hi (i) : Integrable (F i) (J x) :=
    (continuous_const.mul (hat_continuous a.grid i)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hs : a.exactSum f x = ∫ y, ∑ i, F i y ∂J x := by
    rw [integral_finsetSum _ (fun i _ => hi i)]
    unfold exactSum
    refine sum_congr rfl fun i _ => ?_
    rw [show a.weights.bary i x = _ from hw k i x, ← integral_const_mul]
  have hb : |(∫ y, f y ∂J x) - a.exactSum f x| ≤ ε / 2 := by
    rw [hs, ← integral_sub
      (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (integrable_finsetSum _ (fun i _ => hi i)), ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := ε / 2) ?_).trans ?_
    · filter_upwards with y
      rw [Real.norm_eq_abs]
      refine (interpolation a.grid f y).trans (oscillation_le he'.le ?_)
      intro v w hv
      rw [← Real.dist_eq]
      exact (hδ (hv.trans_lt hkm)).le
    · simp
  rw [Real.dist_eq]
  exact (abs_sub_le _ (a.exactSum f x) _).trans_lt (by
    rw [abs_sub_comm (a.exactSum f x)]
    exact (add_lt_add_of_le_of_lt hb (hk x)).trans_eq (add_halves _))

end Stage

end Barycentric

namespace Boca

open Paley.Tree.Realization

variable {m : ℕ} {K E F : Type} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
  [CompleteSpace K] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

abbrev Column (m : ℕ) (K : Type) [NormedAddCommGroup K] := PiLp 2 (fun _ : Fin m => K)

def column (Q : Fin m → K →L[ℝ] E) : K →L[ℝ] Column m E :=
  (PiLp.continuousLinearEquiv 2 ℝ _).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi Q)

omit [CompleteSpace K] [CompleteSpace E] in
theorem column_apply (Q : Fin m → K →L[ℝ] E) (x : K) (i : Fin m) :
    column Q x i = Q i x := rfl

/-- Coordinatewise multiplication on a column of arbitrary Hilbert spaces. -/
def diagonal (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K] :
    (Fin m → ℝ) →⋆ₐ[ℝ] (Column m K →L[ℝ] Column m K) where
  toFun f := column fun i => f i • PiLp.proj 2 _ i
  map_one' := by ext x i; exact one_smul ℝ (x i)
  map_mul' f g := by ext x i; exact mul_smul (f i) (g i) (x i)
  map_zero' := by ext x i; exact zero_smul ℝ (x i)
  map_add' f g := by ext x i; exact add_smul (f i) (g i) (x i)
  commutes' _ := rfl
  map_star' f := by
    refine ContinuousLinearMap.ext fun x => ext_inner_right ℝ fun y => ?_
    rw [star_eq_adjoint, adjoint_inner_left, PiLp.inner_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    change ⟪f i • x i, y i⟫ = ⟪x i, f i • y i⟫
    rw [real_inner_smul_left, real_inner_smul_right]

theorem diagonal_apply (f : Fin m → ℝ) (x : Column m K) (i : Fin m) :
    diagonal K f x i = f i • x i := rfl

def povm (P : Fin m → K →L[ℝ] K) : (Fin m → ℝ) →ₗ[ℝ] (K →L[ℝ] K) where
  toFun f := ∑ i, f i • P i
  map_add' _ _ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.smul_sum, mul_smul]

omit [CompleteSpace K] in
theorem povm_apply (P : Fin m → K →L[ℝ] K) (f : Fin m → ℝ) :
    povm P f = ∑ i, f i • P i := rfl

omit [CompleteSpace K] in
private theorem gram {P : K →L[ℝ] K} (hs : SymOp P) (hp : PosOp P)
    {a b c d : ℝ} (h : ∀ r t : ℝ, 0 ≤ a*r*r + b*r*t + c*t*r + d*t*t) (u v : K) :
    0 ≤ a * ⟪u, P u⟫ + b * ⟪u, P v⟫ + c * ⟪v, P u⟫ + d * ⟪v, P v⟫ := by
  have ha : 0 ≤ a := by simpa using h 1 0
  have hd : 0 ≤ d := by simpa using h 0 1
  have huv : ⟪v, P u⟫ = ⟪u, P v⟫ := by rw [real_inner_comm, hs]
  rw [huv]
  rcases ha.eq_or_lt with he | ha
  · subst a
    have hz := h (-(d + 1)) (b + c)
    have he : b + c = 0 := by nlinarith [sq_nonneg (b + c)]
    nlinarith only [congrArg (· * ⟪u, P v⟫) he, mul_nonneg hd (hp v)]
  have hdet : 0 ≤ 4 * a * d - (b + c)^2 := by
    apply nonneg_of_mul_nonneg_right _ ha
    linarith only [h (-(b + c)) (2 * a)]
  have hq := hp ((2 * a) • u + (b + c) • v)
  simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, huv] at hq
  apply nonneg_of_mul_nonneg_right _ ha
  linarith only [hq, mul_nonneg hdet (hp v)]

abbrev Alphabet (m : ℕ) := EuclideanSpace ℝ (Fin m)

def entry (T : Alphabet m →L[ℝ] Alphabet m) (i : Fin m) :=
  let e := EuclideanSpace.basisFun (Fin m) ℝ i
  ⟪e, T e⟫

/-- The POVM extends to a two-positive map on the full matrix algebra by
discarding off-diagonal entries. This requires no choice of Kraus operators. -/
def povmUCP (P : Fin m → K →L[ℝ] K) (hs : ∀ i, SymOp (P i)) (hp : ∀ i, PosOp (P i))
    (hu : ∑ i, P i = 1) : UCP2 (Alphabet m) K where
  map :=
    { toFun := fun T => povm P (entry T)
      map_add' := by
        intro A B
        rw [← map_add]
        congr 1
        ext
        simp [entry, inner_add_right]
      map_smul' := by
        intro r A
        rw [RingHom.id_apply, ← map_smul]
        congr 1
        ext
        simp [entry, real_inner_smul_right] }
  unital := by
    have he : entry (1 : Alphabet m →L[ℝ] Alphabet m) = 1 := by
      ext
      simp [entry]
    change povm P (entry 1) = 1
    simp [he, povm_apply, hu]
  adjoint T := by
    have he : entry T.adjoint = entry T := by
      ext
      unfold entry
      rw [adjoint_inner_right, real_inner_comm]
    have h (i) : star (P i) = P i := isSelfAdjoint_iff_isSymmetric.mpr (hs i)
    change povm P (entry T.adjoint) = (povm P (entry T)).adjoint
    rw [he]
    simp only [povm_apply, ← star_eq_adjoint, star_sum, star_smul, star_trivial, h]
  pos2 A B C D h u v := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, povm_apply, sum_apply, smul_apply,
      inner_sum, real_inner_smul_right, ← Finset.sum_add_distrib]
    refine Finset.sum_nonneg fun i _ => gram (hs i) (hp i) (fun r t => ?_) u v
    let e := EuclideanSpace.basisFun (Fin m) ℝ i
    simp only [entry]
    have hh := h (r • e) (t • e)
    simp only [map_smul, real_inner_smul_left, real_inner_smul_right] at hh
    unfold e at hh
    linarith only [hh]

theorem povmUCP_diagonal (P : Fin m → K →L[ℝ] K) (hs : ∀ i, SymOp (P i))
    (hp : ∀ i, PosOp (P i)) (hu : ∑ i, P i = 1) (f : Fin m → ℝ) :
    povmUCP P hs hp hu (diagonal ℝ f) = povm P f := by
  change povm P (entry (diagonal ℝ f)) = _
  congr 1
  ext i
  simp [entry, PiLp.inner_apply, diagonal_apply, EuclideanSpace.basisFun_apply]

/-- The weighted alphabet in standard coordinates. The change of coordinates
is multiplication by the square roots of the masses. -/
def weighted (ν f : Fin m → ℝ) : Alphabet m := WithLp.toLp 2 fun i => √(ν i) * f i

theorem weighted_inner {ν : Fin m → ℝ} (hp : ∀ i, 0 < ν i) (f g : Fin m → ℝ) :
    ⟪weighted ν f, weighted ν g⟫ = ∑ i, ν i * f i * g i := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ⟪√(ν i) * f i, √(ν i) * g i⟫ = _
  rw [Real.inner_apply, ← Real.sq_sqrt (hp i).le]
  simp only [Real.sqrt_sq (Real.sqrt_nonneg _)]
  ring

/-- The centered subspace in orthonormal coordinates. -/
def centered (ν : Fin m → ℝ) : Submodule ℝ (Alphabet m) :=
  (innerSL ℝ (weighted ν 1)).ker

theorem centered_iff {ν : Fin m → ℝ} (hp : ∀ i, 0 < ν i) (f : Fin m → ℝ) :
    weighted ν f ∈ centered ν ↔ ∑ i, ν i * f i = 0 := by
  change ⟪weighted ν 1, weighted ν f⟫ = 0 ↔ _
  simp [weighted_inner hp]

theorem weighted_surjective {ν : Fin m → ℝ} (hp : ∀ i, 0 < ν i) :
    Function.Surjective (weighted ν) := by
  intro x
  refine ⟨fun i => x i / √(ν i), ?_⟩
  ext i
  change √(ν i) * (x i / √(ν i)) = x i
  exact mul_div_cancel₀ _ (Real.sqrt_pos.mpr (hp i)).ne'

theorem weighted_mean {ν : Fin m → ℝ} (hp : ∀ i, 0 < ν i) (f : Fin m → ℝ) :
    ⟪weighted ν 1, diagonal ℝ f (weighted ν 1)⟫ = ∑ i, ν i * f i := by
  have h : diagonal ℝ f (weighted ν 1) = weighted ν f := by
    ext i
    change f i * (√(ν i) * 1) = √(ν i) * f i
    ring
  simp [h, weighted_inner hp]

theorem weighted_unit {ν : Fin m → ℝ} (hp : ∀ i, 0 < ν i) (hu : ∑ i, ν i = 1) :
    ‖weighted ν 1‖ = 1 := by
  have he := weighted_inner hp 1 1
  simp only [Pi.one_apply, mul_one, hu, real_inner_self_eq_norm_sq] at he
  nlinarith [norm_nonneg (weighted ν 1)]

variable (Q : Fin m → K →L[ℝ] K)

def effects (i : Fin m) := (Q i).adjoint * Q i

theorem kraus (f : Fin m → ℝ) (x : K) :
    (column Q).adjoint (diagonal K f (column Q x)) = povm (effects Q) f x := by
  refine ext_inner_left ℝ fun y => ?_
  rw [adjoint_inner_right, PiLp.inner_apply, povm_apply, sum_apply, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ⟪Q i y, f i • Q i x⟫ = ⟪y, f i • (Q i).adjoint (Q i x)⟫
  rw [real_inner_smul_right, real_inner_smul_right, adjoint_inner_right]

theorem column_isometry (hu : ∑ i, effects Q i = 1) :
    (column Q).adjoint.comp (column Q) = 1 := by
  refine ContinuousLinearMap.ext fun x => ?_
  simpa [povm_apply, hu] using kraus Q 1 x

open Polynomial in
/-- Nonnegative polynomials summing to one give exactly the Kraus data needed
below on a finite-dimensional spectral model. Only the scalar roots at the
eigenvalues are used. -/
theorem polynomial_kraus [FiniteDimensional ℝ K] {R : ℝ}
    {V : K →L[ℝ] K} (hv : IsSelfAdjoint V)
    (hs : spectrum ℝ V.toLinearMap ⊆ Barycentric.Domain R)
    (p : Fin m → ℝ[X]) (hp : ∀ i (x : Barycentric.Domain R), 0 ≤ (p i).eval x.val)
    (hu : ∑ i, p i = 1) :
    ∃ Q : Fin m → K →L[ℝ] K, (∀ i, effects Q i = aeval V (p i)) ∧
      ∑ i, effects Q i = 1 := by
  let h := hv.isSymmetric
  let eig := h.eigenvalues rfl
  let U := (h.eigenvectorBasis rfl).repr
  let D := (transport U).comp (diagonal ℝ).toAlgHom
  have hd : D eig = V := by
    refine ContinuousLinearMap.ext fun x => U.injective ?_
    change U (transport U (diagonal ℝ eig) x) = U (V x)
    rw [transport_apply]
    ext i
    exact (h.eigenvectorBasis_apply_self_apply rfl x i).symm
  have sym (f : Fin (Module.finrank ℝ K) → ℝ) : (D f).adjoint = D f := by
    have hf : IsSelfAdjoint (diagonal ℝ f) := by
      rw [IsSelfAdjoint, ← map_star]
      rfl
    exact isSelfAdjoint_iff_isSymmetric.mpr (transport_symm hf.isSymmetric U)
  let q := fun i j => √((p i).eval (eig j))
  have he (i) : effects (fun k => D (q k)) i = aeval V (p i) := by
    unfold effects
    rw [sym, ← map_mul, ← hd, aeval_algHom_apply]
    apply congrArg D
    ext j
    have hn := hp i ⟨eig j, hs (h.hasEigenvalue_eigenvalues rfl j).mem_spectrum⟩
    rw [Pi.mul_apply, aeval_pi_apply₂, coe_aeval_eq_eval]
    exact Real.mul_self_sqrt hn
  refine ⟨fun k => D (q k), he, ?_⟩
  simp only [he, ← map_sum, hu, map_one]

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A]

/-- A reducing copy of a representation. -/
structure Copy (π : A →⋆ₐ[ℝ] (E →L[ℝ] E)) (σ : A →⋆ₐ[ℝ] (K →L[ℝ] K)) where
  j : K →L[ℝ] E
  iso : j.adjoint.comp j = 1
  act : ∀ a x, π a (j x) = j (σ a x)

namespace Copy

variable {π : A →⋆ₐ[ℝ] (E →L[ℝ] E)} {σ : A →⋆ₐ[ℝ] (K →L[ℝ] K)} (c : Copy π σ)

theorem back (a : A) (x : E) : c.j.adjoint (π a x) = σ a (c.j.adjoint x) := by
  refine ext_inner_left ℝ fun y => ?_
  rw [adjoint_inner_right, ← adjoint_inner_left, ← star_eq_adjoint, ← map_star, c.act,
    ← adjoint_inner_right c.j, ← adjoint_inner_left (σ a), ← star_eq_adjoint, ← map_star]

theorem cancel (x : K) : c.j.adjoint (c.j x) = x :=
  DFunLike.congr_fun c.iso x

/-- The multiplicative domain identity, including both outside multipliers. -/
theorem bimodule (a b : A) (T : E →L[ℝ] E) :
    stinespring_ucp2 c.j c.iso (π a * T * π b) =
      σ a * stinespring_ucp2 c.j c.iso T * σ b := by
  refine ContinuousLinearMap.ext fun x => ?_
  simp only [stinespring_ucp2_apply, comp_apply, mul_apply_eq_comp, c.act, c.back]

variable (τ : A →⋆ₐ[ℝ] (K →L[ℝ] K))

def changeBlock (a : A) := π a + c.j.comp ((τ a - σ a).comp c.j.adjoint)

theorem change_apply (a : A) (x : E) :
    c.changeBlock τ a x = π a x + c.j (τ a (c.j.adjoint x) - σ a (c.j.adjoint x)) := rfl

theorem change_in (a : A) (x : K) : c.changeBlock τ a (c.j x) = c.j (τ a x) := by
  rw [change_apply, c.cancel, c.act, map_sub]
  abel

theorem change_out (a : A) {x : E} (hx : c.j.adjoint x = 0) :
    c.changeBlock τ a x = π a x := by simp [change_apply, hx]

/-- Replace one reducing block while keeping the action on its orthogonal complement. -/
def replace : A →⋆ₐ[ℝ] (E →L[ℝ] E) where
  toFun := c.changeBlock τ
  map_one' := by simp [changeBlock]
  map_zero' := by simp [changeBlock]
  map_add' a b := by
    refine ContinuousLinearMap.ext fun x => ?_
    simp only [change_apply, map_add, add_apply, map_sub]
    abel
  map_mul' a b := by
    refine ContinuousLinearMap.ext fun x => ?_
    change c.changeBlock τ (a * b) x = c.changeBlock τ a (c.changeBlock τ b x)
    rw [change_apply, map_mul, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp,
      mul_apply_eq_comp, change_apply c τ b, map_add, change_in, change_apply, c.back,
      map_sub (τ a)]
    simp only [map_sub]
    abel
  commutes' r := by simp [changeBlock, Algebra.algebraMap_eq_smul_one]
  map_star' a := by
    simp only [changeBlock, map_star, star_add, map_sub, star_eq_adjoint, adjoint_comp,
      adjoint_adjoint, comp_assoc]

end Copy

/-- Amplification of a representation over an arbitrary set of copies. -/
def copies (I : Type) (π : A →⋆ₐ[ℝ] (E →L[ℝ] E)) :
    A →⋆ₐ[ℝ] (Blocks I E →L[ℝ] Blocks I E) :=
  ⟨(amplify I).comp π.toAlgHom, fun a => by
    change amplify I (π (star a)) = star (amplify I (π a))
    rw [map_star, star_eq_adjoint, star_eq_adjoint]
    refine ContinuousLinearMap.ext fun x => ext_inner_right ℝ fun y => ?_
    rw [adjoint_inner_left, lp.inner_eq_tsum, lp.inner_eq_tsum]
    exact tsum_congr fun i => by rw [amplify_apply, amplify_apply, adjoint_inner_left]⟩

abbrev Pair (K E : Type) [NormedAddCommGroup K] [NormedAddCommGroup E] := WithLp 2 (K × E)

def direct (π : A →⋆ₐ[ℝ] (K →L[ℝ] K)) (σ : A →⋆ₐ[ℝ] (E →L[ℝ] E)) :
    A →⋆ₐ[ℝ] (Pair K E →L[ℝ] Pair K E) where
  toFun a :=
    let e := WithLp.prodContinuousLinearEquiv 2 ℝ K E
    e.symm.toContinuousLinearMap.comp
      (((π a).prodMap (σ a)).comp e.toContinuousLinearMap)
  map_one' := by rw [map_one, map_one]; rfl
  map_zero' := by rw [map_zero, map_zero]; rfl
  map_add' a b := by rw [map_add, map_add]; rfl
  map_mul' a b := by rw [map_mul, map_mul]; rfl
  commutes' r := by
    simp only [Algebra.algebraMap_eq_smul_one, map_smul, map_one]
    rfl
  map_star' a := by
    refine ContinuousLinearMap.ext fun x => ext_inner_right ℝ fun y => ?_
    rw [star_eq_adjoint, adjoint_inner_left]
    change ⟪π (star a) x.fst, y.fst⟫ + ⟪σ (star a) x.snd, y.snd⟫ =
      ⟪x.fst, π a y.fst⟫ + ⟪x.snd, σ a y.snd⟫
    rw [map_star, map_star, star_eq_adjoint, star_eq_adjoint, adjoint_inner_left,
      adjoint_inner_left]

def inclusion (π : A →⋆ₐ[ℝ] (K →L[ℝ] K)) (σ : A →⋆ₐ[ℝ] (E →L[ℝ] E)) :
    Copy (direct π σ) π where
  j := (WithLp.prodContinuousLinearEquiv 2 ℝ K E).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ K E)
  iso := by
    refine ContinuousLinearMap.ext fun x => ext_inner_left ℝ fun y => ?_
    rw [comp_apply, adjoint_inner_right]
    change ⟪y, x⟫ + ⟪(0 : E), 0⟫ = ⟪y, x⟫
    simp
  act a x := by
    change WithLp.toLp 2 (π a x, σ a 0) = WithLp.toLp 2 (π a x, 0)
    rw [map_zero]

variable {I J L : Type}

def repeatVector (v : F) (hv : ‖v‖ = 1) : BasisH I →ₗᵢ[ℝ] Blocks I F :=
  LinearMap.isometryOfInner
    { toFun := fun x => ⟨fun i => x i • v, (lp.memℓp x).mono' (fun i => by
        rw [norm_smul, hv, mul_one])⟩
      map_add' := fun x y => lp.ext (funext fun i => add_smul (x i) (y i) v)
      map_smul' := fun r x => lp.ext (funext fun i => mul_smul r (x i) v) }
    (fun x y => by
      rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
      refine tsum_congr fun i => ?_
      change ⟪x i • v, y i • v⟫ = ⟪x i, y i⟫
      rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
        hv, Real.inner_apply]
      ring)

/-- The Stinespring column split into the base and a vacuum copy of its defect.
The unused vacuum directions allow a fixed multiplicity space for all columns. -/
def root (V : K →L[ℝ] E) (hv : V.adjoint.comp V = 1) (T : E →ₗᵢ[ℝ] F) :
    E →ₗᵢ[ℝ] Pair K F :=
  LinearMap.isometryOfInner
    { toFun := fun x => WithLp.toLp 2 (V.adjoint x, T (x - V (V.adjoint x)))
      map_add' := by
        intro x y
        simp only [map_add, add_sub_add_comm]
        rfl
      map_smul' := by
        intro r x
        simp only [map_smul, ← smul_sub, RingHom.id_apply]
        rfl }
    (fun x y => by
      change ⟪V.adjoint x, V.adjoint y⟫ +
        ⟪T (x - V (V.adjoint x)), T (y - V (V.adjoint y))⟫ = ⟪x, y⟫
      have he (z) : V.adjoint (V z) = z := DFunLike.congr_fun hv z
      rw [T.inner_map_map, inner_sub_left, inner_sub_right, inner_sub_right,
        ← adjoint_inner_left V, ← adjoint_inner_right V, ← adjoint_inner_right V, he]
      abel)

def scalar (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    (i : Fin m) : (Fin m → ℝ) →⋆ₐ[ℝ] (K →L[ℝ] K) where
  toFun f := f i • 1
  map_one' := one_smul ℝ _
  map_mul' f g := by simp [mul_smul, smul_comm (f i)]
  map_zero' := zero_smul ℝ _
  map_add' f g := add_smul (f i) (g i) _
  commutes' _ := by simp [Algebra.algebraMap_eq_smul_one]
  map_star' _ := by simp

def headRep {W : Type} (e : W ≃ J × I) (b : HilbertBasis I ℝ E)
    (π : A →⋆ₐ[ℝ] (E →L[ℝ] E)) : A →⋆ₐ[ℝ] (BasisH W →L[ℝ] BasisH W) :=
  ⟨(Head.rep e b).comp π.toAlgHom, fun a => by
    change Head.rep e b (π (star a)) = star (Head.rep e b (π a))
    rw [map_star, star_eq_adjoint, star_eq_adjoint, Head.adjoint_rep]⟩

theorem direct_apply (π : A →⋆ₐ[ℝ] (K →L[ℝ] K)) (σ : A →⋆ₐ[ℝ] (E →L[ℝ] E))
    (a : A) (x : K) (y : E) :
    direct π σ a (WithLp.toLp 2 (x, y)) = WithLp.toLp 2 (π a x, σ a y) := rfl

def rootCopy (V : K →L[ℝ] E) (hv : V.adjoint.comp V = 1) (T : E →ₗᵢ[ℝ] F)
    (i : Fin m) (π : (Fin m → ℝ) →⋆ₐ[ℝ] (F →L[ℝ] F))
    (ht : ∀ f x, π f (T x) = f i • T x) :
    Copy (direct (scalar K i) π) (scalar E i) where
  j := (root V hv T).toContinuousLinearMap
  iso := (root V hv T).adjoint_comp_self
  act f x := by
    change direct _ _ f (WithLp.toLp 2 (V.adjoint x, T (x - V (V.adjoint x)))) =
      WithLp.toLp 2 (V.adjoint (f i • x), T (f i • x - V (V.adjoint (f i • x))))
    rw [direct_apply, ht, map_smul, map_smul, ← smul_sub, map_smul]
    rfl

section Words

variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]
  (i : I) (j : J) (b : HilbertBasis I ℝ (Alphabet m)) (d : HilbertBasis J ℝ D)
  (ρ : A →⋆ₐ[ℝ] (D →L[ℝ] D))

/-- The copy over the empty tail, including all first letters. -/
def short : Copy (headRep (read₁ i j) b (diagonal ℝ)) (diagonal ℝ) where
  j := (Head.embed (read₁ i j) b .nil).toContinuousLinearMap
  iso := (Head.embed (read₁ i j) b .nil).adjoint_comp_self
  act _ := Head.intertwine _ _ _ _

theorem short_vac : (short i j b).j (b i) = Ω i j :=
  Head.embed_point (read₁ i j) b .nil

theorem short_fix (x : Alphabet m) : P₂ i j ((short i j b).j x) = (short i j b).j x := by
  classical
  refine lp.ext (funext fun w => ?_)
  rw [P₂_apply]
  cases w with
  | nil | cons₁ => rfl
  | cons₂ k t =>
    change 0 = Head.embed (read₁ i j) b .nil x (.cons₂ k t)
    rw [← Head.coord (read₁ i j) b, Head.split_embed]
    change 0 = ⟪b i, (lp.single 2 .nil x : Blocks (Tail₂ i j) (Alphabet m)) (.cons k t)⟫
    simp

variable (q : Fin m)

/-- On the empty tail use a scalar action until the Stinespring block is inserted. -/
def detached := (short i j b).replace (scalar (Alphabet m) q)

theorem detached_vac (f : Fin m → ℝ) : detached i j b q f (Ω i j) = f q • Ω i j := by
  rw [← short_vac i j b]
  change (short i j b).changeBlock (scalar _ q) f _ = _
  rw [Copy.change_in]
  exact map_smul _ (f q) (b i)

theorem detached_push (f : Fin m → ℝ) (hf : ⟪b i, diagonal ℝ f (b i)⟫ = 0)
    (x : FreeProdH i j) (hx : P₂ i j x = 0) :
    P₂ i j (detached i j b q f x) = detached i j b q f x := by
  have ho : (short i j b).j.adjoint x = 0 := by
    refine ext_inner_left ℝ fun y => ?_
    rw [adjoint_inner_right, ← short_fix i j b y, (ortho₂ i j).symm, hx, inner_zero_right,
      inner_zero_right]
  apply P₂_of_ker₁
  change P₁ i j ((short i j b).changeBlock (scalar _ q) f x) = 0
  rw [Copy.change_out _ _ _ ho]
  have hc := Head.compression (read₁ i j) b i (diagonal ℝ f)
  rw [Head.proj_standard, hf] at hc
  change P₁ i j * Head.rep (read₁ i j) b (diagonal ℝ f) * P₁ i j = (0 : ℝ) • P₁ i j at hc
  have h := DFunLike.congr_fun hc x
  simp only [mul_apply_eq_comp, P₁_of_ker₂ i j x hx, zero_smul] at h
  exact h

def second := headRep (read₂ i j) d ρ

theorem second_push (a : A) (ha : ⟪d j, ρ a (d j)⟫ = 0)
    (x : FreeProdH i j) (hx : P₂ i j x = x) : P₂ i j (second i j d ρ a x) = 0 := by
  have hc := Head.compression (read₂ i j) d j (ρ a)
  rw [Head.proj_standard, ha] at hc
  change P₂ i j * Head.rep (read₂ i j) d (ρ a) * P₂ i j = (0 : ℝ) • P₂ i j at hc
  have h := DFunLike.congr_fun hc x
  simp only [mul_apply_eq_comp, hx, zero_smul] at h
  exact h

end Words

variable (π : A →⋆ₐ[ℝ] (K →L[ℝ] K))

/-- The two off-base sectors are distinguished by the first letter.
The range of P contains the defect vacuum and the words starting in factor one. -/
structure Tower (K F : Type) [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    [CompleteSpace K] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (ν : Fin m → ℝ) (τ : A → ℝ) where
  P : F →L[ℝ] F
  symm : SymOp P
  T : Column m K →ₗᵢ[ℝ] F
  fixed : ∀ x, P (T x) = T x
  q : Fin m
  left : (Fin m → ℝ) →⋆ₐ[ℝ] (F →L[ℝ] F)
  right : A →⋆ₐ[ℝ] (F →L[ℝ] F)
  vac : ∀ f x, left f (T x) = f q • T x
  push₁ : ∀ f, (∑ i, ν i * f i) = 0 → ∀ y, P y = 0 → P (left f y) = left f y
  push₂ : ∀ a, τ a = 0 → ∀ y, P y = y → P (right a y) = 0

variable {ν : Fin m → ℝ} {τ : A → ℝ}

/-- The concrete Boca Hilbert space, with all word multiplicities in the second summand. -/
abbrev BocaH (K F : Type) [NormedAddCommGroup K] [NormedAddCommGroup F] := Pair K F

namespace Tower

variable (W : Tower K F ν τ) (hu : ∑ i, effects Q i = 1)

def block := rootCopy (column Q) (column_isometry Q hu) W.T W.q W.left W.vac

def pi₁ := (W.block Q hu).replace (diagonal K)

def pi₂ := direct π W.right

def base := inclusion π W.right

def Φ := stinespring_ucp2 (W.base π).j (W.base π).iso

theorem compress (S : BocaH K F →L[ℝ] BocaH K F) (x : K) :
    W.Φ π S x = (S (WithLp.toLp 2 (x, 0))).fst := by
  refine ext_inner_left ℝ fun y => ?_
  rw [Φ, stinespring_ucp2_apply, comp_apply, adjoint_inner_right, comp_apply]
  change ⟪y, (S (WithLp.toLp 2 (x, 0))).fst⟫ + ⟪(0 : F), (S (WithLp.toLp 2 (x, 0))).snd⟫ = _
  rw [inner_zero_left, add_zero]

theorem intertwine (a : A) (x : K) : W.pi₂ π a ((W.base π).j x) = (W.base π).j (π a x) :=
  (W.base π).act a x

theorem multiplicative_domain (a b : A) (S : BocaH K F →L[ℝ] BocaH K F) :
    W.Φ π (W.pi₂ π a * S * W.pi₂ π b) = π a * W.Φ π S * π b :=
  (W.base π).bimodule a b S

theorem compress₂ (a : A) : W.Φ π (W.pi₂ π a) = π a := by
  refine ContinuousLinearMap.ext fun x => ?_
  rw [compress]
  rfl

theorem first_base (f : Fin m → ℝ) (x : K) :
    ∃ z : F, W.P z = z ∧ W.pi₁ Q hu f (WithLp.toLp 2 (x, 0)) =
      WithLp.toLp 2 (povm (effects Q) f x, z) := by
  have he : WithLp.toLp 2 (x, (0 : F)) = (W.block Q hu).j (column Q x) := by
    change _ = WithLp.toLp 2 ((column Q).adjoint (column Q x),
      W.T (column Q x - column Q ((column Q).adjoint (column Q x))))
    rw [show (column Q).adjoint (column Q x) = x from
      DFunLike.congr_fun (column_isometry Q hu) x, sub_self, map_zero]
  let y := diagonal K f (column Q x)
  refine ⟨W.T (y - column Q (povm (effects Q) f x)), W.fixed _, ?_⟩
  rw [he]
  change (W.block Q hu).changeBlock (diagonal K) f _ = _
  rw [Copy.change_in]
  change WithLp.toLp 2 ((column Q).adjoint y, W.T (y - column Q ((column Q).adjoint y))) = _
  unfold y
  rw [kraus]

theorem compress₁ (f : Fin m → ℝ) : W.Φ π (W.pi₁ Q hu f) = povm (effects Q) f := by
  refine ContinuousLinearMap.ext fun x => ?_
  obtain ⟨z, _, hz⟩ := W.first_base Q hu f x
  rw [compress, hz]
  rfl

theorem first_step (f : Fin m → ℝ) (hf : (∑ i, ν i * f i) = 0)
    (x : K) (y : F) (hy : W.P y = 0) :
    ∃ z : F, W.P z = z ∧ W.pi₁ Q hu f (WithLp.toLp 2 (x, y)) =
      WithLp.toLp 2 (povm (effects Q) f x, z) := by
  obtain ⟨z, hz, he⟩ := W.first_base Q hu f x
  have ho : (W.block Q hu).j.adjoint (WithLp.toLp 2 (0, y)) = 0 := by
    refine ext_inner_left ℝ fun v => ?_
    rw [adjoint_inner_right, inner_zero_right]
    change ⟪(column Q).adjoint v, (0 : K)⟫ +
      ⟪W.T (v - column Q ((column Q).adjoint v)), y⟫ = 0
    rw [inner_zero_right, ← W.fixed, W.symm, hy, inner_zero_right, add_zero]
  have hout : W.pi₁ Q hu f (WithLp.toLp 2 (0, y)) = WithLp.toLp 2 (0, W.left f y) := by
    change (W.block Q hu).changeBlock (diagonal K) f _ = _
    rw [Copy.change_out _ _ _ ho]
    change direct (scalar K W.q) W.left f (WithLp.toLp 2 (0, y)) = _
    rw [direct_apply, map_zero]
  refine ⟨z + W.left f y, by rw [map_add, hz, W.push₁ f hf y hy], ?_⟩
  have hadd (u : K) (v w : F) :
      WithLp.toLp 2 (u, v) + WithLp.toLp 2 (0, w) = WithLp.toLp 2 (u, v + w) := by
    change WithLp.toLp 2 (u + 0, v + w) = _
    rw [add_zero]
  rw [← zero_add y, ← hadd, map_add, he, hout, hadd, zero_add]

/-- Apply the multiplicative domain identity to the two mixed terms. -/
theorem lift (s : Fin m → ℝ) (a d : A) :
    W.Φ π (W.pi₂ π a + W.pi₁ Q hu s * W.pi₂ π d + W.pi₂ π d * W.pi₁ Q hu s) =
      π a + povm (effects Q) s * π d + π d * povm (effects Q) s := by
  have hr := W.multiplicative_domain π 1 d (W.pi₁ Q hu s)
  have hl := W.multiplicative_domain π d 1 (W.pi₁ Q hu s)
  simp only [map_one, one_mul, mul_one, W.compress₁ Q π hu] at hr hl
  rw [map_add, map_add, hr, hl, W.compress₂]

abbrev WordLetter (m : ℕ) (A : Type*) := (Fin m → ℝ) ⊕ A

def mean (ν : Fin m → ℝ) (τ : A → ℝ) : WordLetter m A → ℝ :=
  Sum.elim (fun f => ∑ i, ν i * f i) τ

def image : WordLetter m A → K →L[ℝ] K := Sum.elim (povm (effects Q)) π

def action : WordLetter m A → BocaH K F →L[ℝ] BocaH K F :=
  Sum.elim (W.pi₁ Q hu) (W.pi₂ π)

def sector (a : WordLetter m A) (y : F) :=
  Sum.elim (fun _ => W.P y = y) (fun _ => W.P y = 0) a

theorem step (a : WordLetter m A) (ha : mean ν τ a = 0) (x : K) (y : F)
    (hy : if a.isLeft then W.P y = 0 else W.P y = y) :
    ∃ z : F, W.sector a z ∧ W.action Q π hu a (WithLp.toLp 2 (x, y)) =
      WithLp.toLp 2 (image Q π a x, z) := by
  cases a with
  | inl f => exact W.first_step Q hu f ha x y (by simpa using hy)
  | inr a => exact ⟨W.right a y, W.push₂ a ha y (by simpa using hy), rfl⟩

theorem word_step (a : WordLetter m A) (l : List (WordLetter m A))
    (halt : (a :: l).IsChain (fun u v => u.isLeft ≠ v.isLeft))
    (hc : ∀ u ∈ a :: l, mean ν τ u = 0) (x : K) :
    ∃ z : F, W.sector a z ∧
      ((a :: l).map (W.action Q π hu)).prod (WithLp.toLp 2 (x, 0)) =
        WithLp.toLp 2 (((a :: l).map (image Q π)).prod x, z) := by
  induction l generalizing a with
  | nil =>
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    exact W.step Q π hu a (hc a (List.mem_cons_self ..)) x 0 (by simp)
  | cons b l ih =>
    obtain ⟨hab, ht⟩ := List.isChain_cons_cons.mp halt
    obtain ⟨y, hy, he⟩ := ih b ht fun u h => hc u (List.mem_cons_of_mem _ h)
    rw [List.map_cons, List.prod_cons, mul_apply_eq_comp, he, List.map_cons, List.prod_cons,
      mul_apply_eq_comp]
    apply W.step Q π hu a (hc a (List.mem_cons_self ..))
    cases a <;> cases b <;> first | exact (hab rfl).elim | simpa [sector] using hy

/-- Boca's identity for every linearly alternating centered word, including the empty word. -/
theorem alternating (l : List (WordLetter m A))
    (halt : l.IsChain (fun u v => u.isLeft ≠ v.isLeft))
    (hc : ∀ u ∈ l, mean ν τ u = 0) :
    W.Φ π (l.map (W.action Q π hu)).prod = (l.map (image Q π)).prod := by
  cases l with
  | nil => exact (W.Φ π).unital
  | cons a l =>
    refine ContinuousLinearMap.ext fun x => ?_
    obtain ⟨z, _, he⟩ := W.word_step Q π hu a l halt hc x
    rw [compress, he]
    rfl

end Tower

section Construction

variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]
  (i : I) (j : J) (b : HilbertBasis I ℝ (Alphabet m)) (d : HilbertBasis J ℝ D)
  (e : HilbertBasis L ℝ (Column m K)) (ρ : A →⋆ₐ[ℝ] (D →L[ℝ] D))

def vacuumCopies : Column m K →ₗᵢ[ℝ] Blocks L (FreeProdH i j) :=
  (repeatVector (Ω i j) (by
    have h := omega_unit i j
    rw [real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg (Ω i j)])).comp e.repr.toLinearIsometry

omit [CompleteSpace K] in
theorem vacuumCopies_apply (x : Column m K) (l : L) :
    vacuumCopies i j e x l = e.repr x l • Ω i j := rfl

/-- Concrete word model for the two sectors. The pointed representation ρ
realizes the centering state and can be independent of the arithmetic representation. -/
def wordTower (q : Fin m) (hp : ∀ k, 0 < ν k) (hb : b i = weighted ν 1) :
    Tower K (Blocks L (FreeProdH i j)) ν (fun a => ⟪d j, ρ a (d j)⟫) where
  P := amplify L (P₂ i j)
  symm := amplify_symm (ortho₂ i j).symm L
  T := vacuumCopies i j e
  fixed x := by
    refine lp.ext (funext fun l => ?_)
    rw [amplify_apply, vacuumCopies_apply, map_smul, P₂_vacuum]
  q := q
  left := copies L (detached i j b q)
  right := copies L (second i j d ρ)
  vac f x := by
    refine lp.ext (funext fun l => ?_)
    change detached i j b q f (vacuumCopies i j e x l) = f q • vacuumCopies i j e x l
    rw [vacuumCopies_apply, map_smul, detached_vac, smul_comm]
  push₁ f hf y hy := by
    refine lp.ext (funext fun l => ?_)
    exact detached_push i j b q f (by rw [hb, weighted_mean hp, hf]) (y l)
      (congrArg (fun z : Blocks L (FreeProdH i j) => z l) hy)
  push₂ a ha y hy := by
    refine lp.ext (funext fun l => ?_)
    exact second_push i j d ρ a ha (y l) (congrArg (fun z : Blocks L (FreeProdH i j) => z l) hy)

/-- The word model exists for every probability alphabet and pointed second factor. -/
theorem exists_tower (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    [CompleteSpace K] (hp : ∀ k, 0 < ν k) (hn : ∑ k, ν k = 1) (v : D) (hv : ‖v‖ = 1)
    (ρ : A →⋆ₐ[ℝ] (D →L[ℝ] D)) :
    ∃ (s : Set (Alphabet m)) (t : Set D) (l : Set (Column m K)) (i : s) (j : t),
      Nonempty (Tower K (Blocks l (FreeProdH i j)) ν (fun a => ⟪v, ρ a v⟫)) := by
  obtain ⟨s, b, i, hi⟩ := Fock.pointed_basis _ (weighted_unit hp hn)
  obtain ⟨t, d, j, hj⟩ := Fock.pointed_basis v hv
  obtain ⟨l, e, _⟩ := exists_hilbertBasis ℝ (Column m K)
  have h : Nonempty (Fin m) := by
    by_contra! he
    simp at hn
  obtain ⟨q⟩ := h
  refine ⟨s, t, l, i, j, ?_⟩
  rw [← hj]
  exact ⟨wordTower i j b d e ρ q hp hi⟩

end Construction

open Tower in
/-- Davidson–Kakariadis, Theorem 3.4, for a finite diagonal Kraus map and a
representation. The two representations act on one Hilbert space. Their
products evaluate words in the full free product before compression.
The second centering state is supplied in pointed (e.g. GNS) form. -/
theorem boca (hu : ∑ i, effects Q i = 1) (hp : ∀ i, 0 < ν i) (hn : ∑ i, ν i = 1)
    {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]
    (ρ : A →⋆ₐ[ℝ] (D →L[ℝ] D)) (v : D) (hv : ‖v‖ = 1) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (ι : K →L[ℝ] H) (hi : ι.adjoint.comp ι = 1)
      (p : (Fin m → ℝ) →⋆ₐ[ℝ] (H →L[ℝ] H)) (r : A →⋆ₐ[ℝ] (H →L[ℝ] H)),
      let Ψ := stinespring_ucp2 ι hi
      (∀ a x, r a (ι x) = ι (π a x)) ∧
      (∀ f, Ψ (p f) = povm (effects Q) f) ∧ (∀ a, Ψ (r a) = π a) ∧
      (∀ a b S, Ψ (r a * S * r b) = π a * Ψ S * π b) ∧
      (∀ s a d, Ψ (r a + p s * r d + r d * p s) =
        π a + povm (effects Q) s * π d + π d * povm (effects Q) s) ∧
      ∀ l : List (WordLetter m A), l.IsChain (fun a b => a.isLeft ≠ b.isLeft) →
        (∀ a ∈ l, mean ν (fun z => ⟪v, ρ z v⟫) a = 0) →
        Ψ (l.map (Sum.elim p r)).prod = (l.map (image Q π)).prod := by
  obtain ⟨s, t, l, i, j, ⟨W⟩⟩ := exists_tower K hp hn v hv ρ
  exact ⟨BocaH K (Blocks l (FreeProdH i j)), inferInstance, inferInstance, inferInstance,
    (W.base π).j, (W.base π).iso, W.pi₁ Q hu, W.pi₂ π, W.intertwine π,
    W.compress₁ Q π hu, W.compress₂ π, W.multiplicative_domain π, W.lift Q π hu,
    W.alternating Q π hu⟩

end Boca

end Paley.FreeProb
