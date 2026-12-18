/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.FreeProb.SubordinationEdge
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# The concrete quartet corner

Polynomial evaluation on a symmetric contraction can be tested on finite-dimensional
compressions. The root state on the two-color line is integration in the angle variable.
Its full support makes the compression to the cyclic subspace norm determining.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.FreeProb

open Paley.Tree Paley.Tree.Realization Quartet Filter Set MeasureTheory
open scoped RealInnerProductSpace Topology

local notation "B" => ContinuousMap Base ℝ
local notation "Op" => TreeH →L[ℝ] TreeH

/-- Six copies indexed by the edges of the complete graph on four letters. -/
abbrev QuartetH := Blocks (Fin 6) TreeH

theorem quartetH_complete : CompleteSpace QuartetH := inferInstance

open TopologicalSpace in
theorem quartetH_separable : SeparableSpace QuartetH := by
  let : Countable FreeFourInv := by unfold FreeFourInv; infer_instance
  let b := blockBasis (Fin 6) treeBasis
  have hs := (Set.countable_range b).isSeparable.span (R := ℝ) |>.closure
  change IsSeparable (↑(Submodule.span ℝ (Set.range b)).topologicalClosure : Set QuartetH) at hs
  rw [b.dense_span, Submodule.top_coe] at hs
  exact isSeparable_univ_iff.mp hs

def pairOf : Fin 6 → Fin 4 × Fin 4 := ![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

theorem pairOf_ne (i : Fin 6) : (pairOf i).1 ≠ (pairOf i).2 := by fin_cases i <;> decide

/-! ## Polynomial calculus by finite compression -/

open Polynomial (aeval)

abbrev quartetPoly := Polynomial.toContinuousMapOnAlgHom (Icc (-1 : ℝ) 1)

private theorem poly_dense : DenseRange quartetPoly := by
  intro f
  rw [← polynomialFunctions_coe]
  exact continuousMap_mem_polynomialFunctions_closure _ _ f

-- Keep the intermediate vectors on which the eigenvector equation will be tested.
private theorem finite_test (Y : Op) (x : TreeH) (p : Polynomial ℝ) :
    ∃ s : Finset TreeH, ∀ (e : TreeH) (t : ℝ),
      (∀ v ∈ s, ⟪e, Y v⟫ = t * ⟪e, v⟫) →
      ⟪e, aeval Y p x⟫ = p.eval t * ⟪e, x⟫ := by
  classical
  induction p using Polynomial.induction_on with
  | C r =>
    refine ⟨∅, fun e t _ => ?_⟩
    rw [Polynomial.aeval_C, Polynomial.eval_C, Algebra.algebraMap_eq_smul_one,
      _root_.smul_apply, one_apply_eq_self, real_inner_smul_right]
  | add p q hp hq =>
    obtain ⟨s, hs⟩ := hp
    obtain ⟨r, hr⟩ := hq
    refine ⟨s ∪ r, fun e t h => ?_⟩
    rw [map_add, _root_.add_apply, inner_add_right, Polynomial.eval_add, add_mul,
      hs e t (fun v hv => h v (Finset.mem_union_left _ hv)),
      hr e t (fun v hv => h v (Finset.mem_union_right _ hv))]
  | monomial n r ih =>
    obtain ⟨s, hs⟩ := ih
    let p := Polynomial.C r * Polynomial.X ^ n
    refine ⟨insert (aeval Y p x) s, fun e t h => ?_⟩
    rw [pow_succ, ← mul_assoc, mul_comm _ Polynomial.X, map_mul, Polynomial.aeval_X,
      mul_apply_eq_comp, h _ (Finset.mem_insert_self _ _),
      hs e t (fun v hv => h v (Finset.mem_insert_of_mem hv)),
      Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_X, mul_assoc t,
      Polynomial.eval_mul]

private theorem spectral_bound (Y : Op) (hy : SymOp Y) (hn : ∀ x, ‖Y x‖ ≤ ‖x‖)
    (p : Polynomial ℝ) : ‖aeval Y p‖ ≤ 1 * ‖quartetPoly p‖ := by
  classical
  rw [one_mul]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  obtain ⟨s, hs⟩ := finite_test Y x p
  let y := aeval Y p x
  let V := Submodule.span ℝ (↑(insert x (insert y s) : Finset TreeH) : Set TreeH)
  let u : V := ⟨x, Submodule.subset_span (by simp)⟩
  let v : V := ⟨y, Submodule.subset_span (by simp)⟩
  let L : V →ₗ[ℝ] V :=
    (V.orthogonalProjectionOnto.comp (Y.comp V.subtypeL)).toLinearMap
  have hL : L.IsSymmetric := by
    intro a b
    change ⟪V.orthogonalProjectionOnto (Y a), b⟫ = ⟪a, V.orthogonalProjectionOnto (Y b)⟫
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right, hy]
  let b := hL.eigenvectorBasis rfl
  let t := hL.eigenvalues rfl
  have he (i) : L (b i) = t i • b i := hL.apply_eigenvectorBasis rfl i
  have ht (i) : t i ∈ Icc (-1 : ℝ) 1 := by
    have h : ‖L (b i)‖ ≤ ‖b i‖ :=
      (V.norm_orthogonalProjectionOnto_apply_le _).trans (hn _)
    rw [he, norm_smul, b.orthonormal.1 i, mul_one, Real.norm_eq_abs] at h
    exact abs_le.mp h
  change ‖v‖ ≤ ‖quartetPoly p‖ * ‖u‖
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow,
    ← b.sum_sq_norm_inner_right, ← b.sum_sq_norm_inner_right, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h : ⟪b i, v⟫ = p.eval (t i) * ⟪b i, u⟫ := by
    apply hs (b i) (t i)
    intro z hz
    let w : V := ⟨z, Submodule.subset_span (by simp [hz])⟩
    change ⟪(b i : TreeH), Y (w : TreeH)⟫ = t i * ⟪b i, w⟫
    rw [← V.inner_orthogonalProjectionOnto_eq_of_mem_left]
    change ⟪b i, L w⟫ = _
    rw [← hL, he]
    exact real_inner_smul_left (b i) w (t i)
  rw [h, norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _)
      ((quartetPoly p).norm_coe_le_norm ⟨t i, ht i⟩) _) (sq_nonneg _)

private theorem extend_alg {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (f : Polynomial ℝ →ₐ[ℝ] A) (h : ∀ p, ‖f p‖ ≤ 1 * ‖quartetPoly p‖) :
    ∃ F : B →ₐ[ℝ] A, (∀ p, F (quartetPoly p) = f p) ∧ ∀ u, ‖F u‖ ≤ ‖u‖ := by
  let G := f.toLinearMap.extendOfNorm quartetPoly.toLinearMap
  have hg : DenseRange quartetPoly.toLinearMap := poly_dense
  have hn : ∀ p, ‖f.toLinearMap p‖ ≤ 1 * ‖quartetPoly.toLinearMap p‖ := h
  have he (p) : G (quartetPoly p) = f p := LinearMap.extendOfNorm_eq hg ⟨1, hn⟩ p
  have hm (u v : B) : G (u * v) = G u * G v := by
    induction u using poly_dense.induction_on with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih p =>
      induction v using poly_dense.induction_on with
      | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
      | ih q => rw [← map_mul, he, he, he, map_mul]
  refine ⟨{ G.toLinearMap with
            map_one' := by change G 1 = 1; rw [← map_one quartetPoly, he, map_one]
            map_zero' := map_zero G
            map_mul' := hm
            commutes' := fun r => by
              change G (algebraMap ℝ B r) = _
              rw [← quartetPoly.commutes, he, f.commutes] }, he, fun u => ?_⟩
  exact (LinearMap.norm_extendOfNorm_apply_le hg 1 hn u).trans_eq (one_mul _)

def pairY (a b : Fin 4) : Op := (1 / 2 : ℝ) • (S a + S b)

private theorem pairY_symm (a b : Fin 4) : SymOp (pairY a b) := by
  intro x y
  simp only [pairY, _root_.smul_apply, _root_.add_apply, real_inner_smul_left,
    real_inner_smul_right, inner_add_left, inner_add_right, S_symm _ _ _]

private theorem pairY_bound (a b : Fin 4) (x : TreeH) : ‖pairY a b x‖ ≤ ‖x‖ := by
  have hs (c) : ‖S c x‖ = ‖x‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, S_orthogonal]
  rw [pairY, _root_.smul_apply, _root_.add_apply, norm_smul, Real.norm_of_nonneg (by norm_num)]
  linarith [norm_add_le (S a x) (S b x), hs a, hs b]

theorem pair_exists (a b : Fin 4) :
    ∃ F : B →ₐ[ℝ] (Op), (∀ p, F (quartetPoly p) = aeval (pairY a b) p) ∧
      ∀ u, ‖F u‖ ≤ ‖u‖ :=
  extend_alg _ (spectral_bound _ (pairY_symm a b) (pairY_bound a b))

/-- Uniform extension of polynomial evaluation at the average of two involutions. -/
def pairFuncCalc (a b : Fin 4) (_hab : a ≠ b) : B →ₐ[ℝ] (Op) :=
  (pair_exists a b).choose

variable (a b : Fin 4) (hab : a ≠ b)

theorem pairFuncCalc_contractive (u : B) : ‖pairFuncCalc a b hab u‖ ≤ ‖u‖ :=
  (pair_exists a b).choose_spec.2 u

theorem pairFuncCalc_continuous : Continuous (pairFuncCalc a b hab) :=
  ((pairFuncCalc a b hab).toLinearMap.mkContinuous 1 (fun u =>
    (pairFuncCalc_contractive a b hab u).trans_eq (one_mul _).symm)).continuous

def baseCoord : B := ⟨Subtype.val, continuous_subtypeVal⟩

theorem pairFuncCalc_coord :
    pairFuncCalc a b hab baseCoord = (1 / 2 : ℝ) • (S a + S b) := by
  have h : baseCoord = quartetPoly Polynomial.X := by ext i; simp [baseCoord, quartetPoly]
  rw [h]
  exact ((pair_exists a b).choose_spec.1 Polynomial.X).trans (Polynomial.aeval_X _)

theorem pairFuncCalc_symm (u : B) : SymOp (pairFuncCalc a b hab u) := by
  let F := pairFuncCalc a b hab
  have hc := pairFuncCalc_continuous a b hab
  have hi : SymOp (F baseCoord) := by
    rw [show F baseCoord = pairY a b from pairFuncCalc_coord a b hab]
    exact pairY_symm a b
  refine ContinuousMap.induction_on_of_compact (p := fun u => SymOp (F u))
    ?_ hi ?_ ?_ ?_ ?_ u
  · intro r x y
    change ⟪F (algebraMap ℝ B r) x, y⟫ = ⟪x, F (algebraMap ℝ B r) y⟫
    rw [F.commutes, Algebra.algebraMap_eq_smul_one, _root_.smul_apply, _root_.smul_apply,
      real_inner_smul_left, real_inner_smul_right, one_apply_eq_self, one_apply_eq_self]
  · rw [star_trivial]; exact hi
  · intro f g hf hg x y
    rw [map_add, _root_.add_apply, _root_.add_apply, inner_add_left, inner_add_right, hf, hg]
  · intro f g hf hg x y
    rw [map_mul, mul_apply_eq_comp, hf, hg, ← map_mul, mul_comm f g, map_mul, mul_apply_eq_comp]
  · intro f h x y
    have hF : Continuous F := hc
    refine (isClosed_eq (show Continuous (fun u => ⟪F u x, y⟫) by fun_prop)
      (show Continuous (fun u => ⟪x, F u y⟫) by fun_prop)).mem_of_frequently_of_tendsto
        (f := id) ?_ tendsto_id
    exact h.mono fun _ hu => hu x y

theorem pairFuncCalc_pos (u : B) (hu : 0 ≤ ⇑u) : PosOp (pairFuncCalc a b hab u) := by
  let v : B := ⟨fun t => Real.sqrt (u t), by fun_prop⟩
  have h : u = v * v := by ext t; exact (Real.mul_self_sqrt (hu t)).symm
  intro x
  rw [h, map_mul, mul_apply_eq_comp, ← pairFuncCalc_symm a b hab v]
  exact real_inner_self_nonneg

/-- Real Chebyshev polynomials restricted to the base. -/
def chebT : ℕ → B
  | 0 => 1
  | 1 => baseCoord
  | n + 2 => (2 : ℝ) • (baseCoord * chebT (n + 1)) - chebT n

theorem chebT_apply (n : ℕ) (i : Base) :
    chebT n i = Real.cos (n * Real.arccos i) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [chebT]
  | one => simp [chebT, baseCoord, Real.cos_arccos i.property.1 i.property.2]
  | more n h k =>
    let t := Real.arccos i
    have e : Real.cos (((n : ℝ) + 2) * t) + Real.cos (n * t) =
        2 * Real.cos (((n : ℝ) + 1) * t) * (i : ℝ) := by
      rw [Real.cos_add_cos, show (((n : ℝ) + 2) * t + n * t) / 2 = (n + 1) * t by ring,
        show (((n : ℝ) + 2) * t - n * t) / 2 = t by ring,
        show Real.cos t = i from Real.cos_arccos i.property.1 i.property.2]
    change 2 * ((i : ℝ) * chebT (n + 1) i) - chebT n i = _
    rw [k, h]
    push_cast
    unfold t at e
    linarith

theorem pairFuncCalc_chebT (n : ℕ) (x : TreeH) (w : FreeFourInv) :
    pairFuncCalc a b hab (chebT n) x w = chebPairOp a b n x w := by
  induction n using Nat.twoStepInduction generalizing w with
  | zero => rw [chebT, map_one]; rfl
  | one =>
    rw [chebT, pairFuncCalc_coord, _root_.smul_apply, _root_.add_apply]
    change 1 / 2 * (S a x w + S b x w) = (_ + _) / 2
    rw [S_apply, S_apply]
    ring
  | more n h k =>
    rw [chebT, map_sub, map_smul, map_mul, pairFuncCalc_coord, _root_.sub_apply,
      _root_.smul_apply, mul_apply_eq_comp, _root_.smul_apply, _root_.add_apply]
    simp only [lp.coeFn_sub, lp.coeFn_smul, lp.coeFn_add, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, S_apply, genOp, k, h,
      chebPairOp, pairAvgOp, smul_eq_mul]
    ring

theorem chebT_two : chebT 2 = baseT₂ := by
  ext i
  change 2 * ((i : ℝ) * i) - 1 = 2 * (i : ℝ) ^ 2 - 1
  ring

theorem pairFuncCalc_baseT₂ :
    pairFuncCalc a b hab baseT₂ = (1 / 2 : ℝ) • (S a * S b + S b * S a) := by
  refine ContinuousLinearMap.ext fun x => lp.ext <| funext fun w => ?_
  rw [← chebT_two, pairFuncCalc_chebT, chebPairOp_eq_half_alt _ _ _ (by decide),
    _root_.smul_apply, _root_.add_apply, mul_apply_eq_comp, mul_apply_eq_comp]
  change (_ + _) / 2 = 1 / 2 * (S a (S b x) w + S b (S a x) w)
  simp only [S_apply, genOp, altOp, altWordList, rightMulList]
  ring

def reducedTreeAlg : Subalgebra ℝ (Op) := (Algebra.adjoin ℝ (range S)).topologicalClosure

theorem S_mem_reduced (c : Fin 4) : S c ∈ reducedTreeAlg :=
  subset_closure (Algebra.subset_adjoin (mem_range_self c))

theorem X_mem_reduced : X ∈ reducedTreeAlg :=
  reducedTreeAlg.smul_mem (reducedTreeAlg.sum_mem fun c _ => S_mem_reduced c) _

theorem pairFuncCalc_mem (u : B) : pairFuncCalc a b hab u ∈ reducedTreeAlg := by
  induction u using poly_dense.induction_on with
  | hp =>
    have hc : IsClosed (reducedTreeAlg : Set (Op)) := Subalgebra.isClosed_topologicalClosure _
    exact hc.preimage (pairFuncCalc_continuous a b hab)
  | ih p =>
    rw [show pairFuncCalc a b hab (quartetPoly p) = aeval (pairY a b) p from
      (pair_exists a b).choose_spec.1 p]
    refine (Algebra.adjoin_le ?_ : Algebra.adjoin ℝ {pairY a b} ≤ reducedTreeAlg)
      (Polynomial.aeval_mem_adjoin_singleton _ _)
    exact singleton_subset_iff.mpr
      (reducedTreeAlg.smul_mem (reducedTreeAlg.add_mem (S_mem_reduced a) (S_mem_reduced b)) _)

/-! ## The cyclic subspace of the distinguished pair -/

private theorem cheb_induction {P : B → Prop} (hc : IsClosed {u | P u})
    (ha : ∀ u v, P u → P v → P (u + v)) (hs : ∀ (r : ℝ) u, P u → P (r • u))
    (ht : ∀ n, P (chebT n)) (u : B) : P u := by
  have step (p : Polynomial ℝ) (h : ∀ n, P (quartetPoly p * chebT n)) :
      ∀ n, P (quartetPoly (p * Polynomial.X) * chebT n) := by
    have hx : quartetPoly Polynomial.X = baseCoord := by ext i; simp [quartetPoly, baseCoord]
    intro n
    rw [map_mul, hx, mul_assoc]
    cases n with
    | zero => rw [chebT, mul_one]; exact h 1
    | succ n =>
      have e : baseCoord * chebT (n + 1) =
          (1 / 2 : ℝ) • (chebT (n + 2) + chebT n) := by
        rw [chebT, sub_add_cancel, smul_smul]
        norm_num
      rw [e, mul_smul_comm, mul_add]
      exact hs _ _ (ha _ _ (h _) (h _))
  refine poly_dense.induction_on u hc fun p => ?_
  suffices ∀ n, P (quartetPoly p * chebT n) by simpa [chebT] using this 0
  induction p using Polynomial.induction_on with
  | C r =>
    intro n
    have he : quartetPoly (Polynomial.C r) = algebraMap ℝ B r := quartetPoly.commutes r
    rw [he, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    exact hs _ _ (ht n)
  | add p q h k => intro n; rw [map_add, add_mul]; exact ha _ _ (h n) (k n)
  | monomial n r h => rw [pow_succ, ← mul_assoc]; exact step _ h

local notation "F₀" => pairFuncCalc 0 1 (by decide)
local notation "α₀" => altWord (by decide : (0 : Fin 4) ≠ 1)
local notation "α₁" => altWord (by decide : (1 : Fin 4) ≠ 0)

private theorem line_cont : Continuous F₀ := pairFuncCalc_continuous _ _ _

private theorem line_symm (u : B) : SymOp (F₀ u) := pairFuncCalc_symm _ _ _ _

private theorem line_inner (n : ℕ) (x : TreeH) :
    ⟪F₀ (chebT n) Ω, x⟫ = spine x n := by
  rw [line_symm, Ω, treeBasis_inner, pairFuncCalc_chebT, spine_chebyshev]

private theorem line_coord (n : ℕ) (w : FreeFourInv) :
    F₀ (chebT n) Ω w =
      ((if α₀ n = w then (1 : ℝ) else 0) + (if α₁ n = w then 1 else 0)) / 2 := by
  rw [← treeBasis_inner, real_inner_comm, line_inner, spine, ← treeBasis_inner,
    ← treeBasis_inner (α₁ n), orthonormal_iff_ite.mp treeBasis.orthonormal,
    orthonormal_iff_ite.mp treeBasis.orthonormal]

/-- Vacuum state for the distinguished pair. -/
def quartetTau : B →L[ℝ] ℝ :=
  { toFun := fun u => ⟪Ω, F₀ u Ω⟫
    map_add' := by intro u v; rw [map_add, _root_.add_apply, inner_add_right]
    map_smul' := by
      intro r u
      rw [map_smul, _root_.smul_apply, real_inner_smul_right]
      rfl
    cont := by have := line_cont; fun_prop }

theorem quartetTau_one : quartetTau 1 = 1 := by
  change ⟪Ω, F₀ 1 Ω⟫ = 1
  rw [map_one]
  exact omega_unit

theorem quartetTau_pos (u : B) (h : 0 ≤ ⇑u) : 0 ≤ quartetTau u :=
  pairFuncCalc_pos _ _ _ u h Ω

private theorem tau_cheb (n : ℕ) : quartetTau (chebT (n + 1)) = 0 := by
  change ⟪treeBasis rootWord, F₀ _ Ω⟫ = 0
  rw [treeBasis_inner, line_coord]
  have h₀ : α₀ (n + 1) ≠ rootWord := fun h => nomatch congrArg Subtype.val h
  have h₁ : α₁ (n + 1) ≠ rootWord := fun h => nomatch congrArg Subtype.val h
  simp [h₀, h₁]

open scoped Real

private def cosBase (t : ℝ) : Base := ⟨Real.cos t, Real.cos_mem_Icc t⟩

private theorem cos_cont (u : B) : Continuous (fun t => u (cosBase t)) :=
  u.continuous.comp (Real.continuous_cos.subtype_mk _)

private def angleIntegral : B →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun u : B => ∫ t in (0 : ℝ)..π, u (cosBase t)
      map_add' := fun u v => intervalIntegral.integral_add
        ((cos_cont u).intervalIntegrable _ _) ((cos_cont v).intervalIntegrable _ _)
      map_smul' := fun r u => intervalIntegral.integral_smul r (fun t => u (cosBase t)) }
    π fun u => by
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (fun t _ => u.norm_coe_le_norm (cosBase t))).trans_eq ?_
      rw [sub_zero, abs_of_pos Real.pi_pos, mul_comm]

private theorem tau_integral (u : B) : angleIntegral u = π * quartetTau u := by
  refine cheb_induction (P := fun f => angleIntegral f = π * quartetTau f)
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_ ?_ ?_ u
  · intro f g hf hg
    rw [map_add, map_add, hf, hg, mul_add]
  · intro r f hf
    rw [map_smul, map_smul, hf, smul_eq_mul, smul_eq_mul, mul_left_comm]
  · rintro (_ | n)
    · rw [chebT, quartetTau_one]
      change (∫ _ in (0 : ℝ)..π, (1 : ℝ)) = π * 1
      simp
    rw [tau_cheb, mul_zero]
    change (∫ t in (0 : ℝ)..π, chebT (n + 1) (cosBase t)) = 0
    have he : (∫ t in (0 : ℝ)..π, chebT (n + 1) (cosBase t)) =
        ∫ t in (0 : ℝ)..π, Real.cos ((↑(n + 1 : ℕ) : ℝ) * t) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le Real.pi_pos.le]
      intro t ht
      dsimp only
      rw [chebT_apply, cosBase, Real.arccos_cos ht.1 ht.2]
    rw [he, intervalIntegral.integral_comp_mul_left _ (by positivity), integral_cos,
      Real.sin_nat_mul_pi, mul_zero, Real.sin_zero, sub_zero, smul_zero]

private theorem tau_strict (u : B) (h : ∀ i, 0 ≤ u i) (i : Base) (hi : 0 < u i) :
    0 < quartetTau u := by
  apply pos_of_mul_pos_right _ Real.pi_pos.le
  rw [← tau_integral]
  have h₀ : (∫ _ in (0 : ℝ)..π, (0 : ℝ)) = 0 := by simp
  rw [← h₀]
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    Real.pi_pos continuousOn_const (cos_cont u).continuousOn (fun t _ => h _) ?_
  refine ⟨Real.arccos i, ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩, ?_⟩
  rwa [show cosBase (Real.arccos i) = i from
    Subtype.ext (Real.cos_arccos i.property.1 i.property.2)]

-- Localize to the negative part of g. The angle measure charges every open interval.
private theorem tau_detect (g : B) (h : ∀ v : B, 0 ≤ quartetTau (v * g * v)) :
    ∀ i, 0 ≤ g i := by
  intro i
  by_contra! hi
  let v : B := ⟨fun j => max (-g j) 0, by fun_prop⟩
  have hp : ∀ j, 0 ≤ (-(v * g * v)) j := by
    intro j
    change 0 ≤ -(max (-g j) 0 * g j * max (-g j) 0)
    rcases le_total (g j) 0 with hj | hj
    · exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (le_max_right _ _) hj) (le_max_right _ _))
    · simp [max_eq_right (neg_nonpos.mpr hj)]
  have ht : 0 < (-(v * g * v)) i := by
    change 0 < -(max (-g i) 0 * g i * max (-g i) 0)
    rw [max_eq_left (neg_nonneg.mpr hi.le)]
    exact neg_pos.mpr (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) hi)
      (by linarith))
  have he := tau_strict _ hp i ht
  rw [map_neg] at he
  exact (not_lt.mpr (h v)) (neg_pos.mp he)

/-- Matrix elements of the compression to the cyclic subspace of the pair average. -/
def SpineForm (T : Op) (g : B) : Prop :=
  ∀ u v : B, ⟪F₀ u Ω, T (F₀ v Ω)⟫ = quartetTau (u * g * v)

private theorem tau_mul (u g v : B) :
    quartetTau (u * g * v) = ⟪F₀ u Ω, F₀ g (F₀ v Ω)⟫ := by
  change ⟪Ω, F₀ _ Ω⟫ = _
  rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, line_symm]

theorem SpineForm.positive {T : Op} {g : B} (h : SpineForm T g) (hp : PosOp T) : 0 ≤ ⇑g :=
  tau_detect g fun v => (h v v) ▸ hp (F₀ v Ω)

theorem SpineForm.bound_of_cyclic {T : Op} {g : B} (h : SpineForm T g)
    {C : ℝ} (hC : 0 ≤ C) (ht : ∀ v : B, ‖T (F₀ v Ω)‖ ≤ C * ‖F₀ v Ω‖) :
    ‖g‖ ≤ C := by
  let c : B := C • (1 : B)
  have e (v : B) : quartetTau (v * c * v) = C * ‖F₀ v Ω‖ ^ 2 := by
    rw [tau_mul, show c = C • (1 : B) from rfl, map_smul, map_one, _root_.smul_apply,
      one_apply_eq_self, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have p (v : B) : |quartetTau (v * g * v)| ≤ quartetTau (v * c * v) := by
    rw [← h, e, sq, ← mul_assoc, mul_comm (C * _)]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (ht v) (norm_nonneg _))
  have l := tau_detect (c + g) fun v => by
    rw [mul_add, add_mul, map_add]; linarith [(abs_le.mp (p v)).1]
  have r := tau_detect (c - g) fun v => by
    rw [mul_sub, sub_mul, map_sub]; exact sub_nonneg.mpr (abs_le.mp (p v)).2
  refine (g.norm_le hC).mpr fun i => ?_
  rw [Real.norm_eq_abs, abs_le]
  have hc : c i = C := mul_one _
  have hl : 0 ≤ c i + g i := l i
  have hr : 0 ≤ c i - g i := r i
  constructor <;> linarith

theorem SpineForm.bound {T : Op} {g : B} (h : SpineForm T g) : ‖g‖ ≤ ‖T‖ :=
  h.bound_of_cyclic (norm_nonneg _) fun _ => T.le_opNorm _

/-- Testing on the two-color cyclic subspace gives the exact uniform norm. -/
theorem pairFuncCalc_cyclic_bound (u : B) {C : ℝ} (hC : 0 ≤ C) :
    ‖u‖ ≤ C ↔ ∀ v : B, ‖F₀ u (F₀ v Ω)‖ ≤ C * ‖F₀ v Ω‖ := by
  have hf : SpineForm (F₀ u) u := fun f g => (tau_mul f u g).symm
  refine ⟨fun hu v => ((F₀ u).le_opNorm _).trans ?_, hf.bound_of_cyclic hC⟩
  exact mul_le_mul_of_nonneg_right ((pairFuncCalc_contractive _ _ _ u).trans hu)
    (norm_nonneg _)

theorem pairFuncCalc_zero_one_norm (u : B) : ‖F₀ u‖ = ‖u‖ :=
  le_antisymm (pairFuncCalc_contractive _ _ _ u)
    ((pairFuncCalc_cyclic_bound u (norm_nonneg _)).mpr fun _ => (F₀ u).le_opNorm _)

theorem string_mem (l : List (Fin 4)) : stringOp l ∈ reducedTreeAlg := by
  induction l with
  | nil => exact reducedTreeAlg.one_mem
  | cons c l ih => exact reducedTreeAlg.mul_mem (S_mem_reduced c) ih

private theorem reduced_induction {P : (Op) → Prop} (hc : IsClosed {T | P T})
    (hz : P 0) (ha : ∀ T U, P T → P U → P (T + U))
    (hs : ∀ (r : ℝ) T, P T → P (r • T)) (hw : ∀ l, P (stringOp l))
    {T : Op} (ht : T ∈ reducedTreeAlg) : P T := by
  have words {U : Op} (h : U ∈ Submonoid.closure (range S)) : ∃ l, U = stringOp l := by
    induction h using Submonoid.closure_induction with
    | mem _ h =>
      obtain ⟨c, rfl⟩ := h
      exact ⟨[c], (mul_one _).symm⟩
    | one => exact ⟨[], rfl⟩
    | mul _ _ _ _ h k =>
      obtain ⟨l, rfl⟩ := h
      obtain ⟨r, rfl⟩ := k
      refine ⟨l ++ r, ContinuousLinearMap.ext fun x => lp.ext <| funext fun w => ?_⟩
      rw [mul_apply_eq_comp, stringOp_apply, stringOp_apply, stringOp_apply,
        rightMulList_append]
  refine closure_minimal ?_ hc ht
  intro U h
  change U ∈ (Algebra.adjoin ℝ (range S)).toSubmodule at h
  rw [Algebra.adjoin_eq_span] at h
  change P U
  induction h using Submodule.span_induction with
  | mem _ h => obtain ⟨l, rfl⟩ := words h; exact hw l
  | zero => exact hz
  | add _ _ _ _ h k => exact ha _ _ h k
  | smul r _ _ h => exact hs r _ h

private theorem scale_left (r : ℝ) (T U : Op) : (r • T) * U = r • (T * U) := rfl

private theorem scale_right (r : ℝ) (T U : Op) : T * (r • U) = r • (T * U) :=
  ContinuousLinearMap.ext fun x => T.map_smul r (U x)

private theorem left_comm (c : Fin 4) {T : Op} (ht : T ∈ reducedTreeAlg) :
    T * permute (letter true c) = permute (letter true c) * T := by
  refine reduced_induction (P := fun U =>
    U * permute (letter true c) = permute (letter true c) * U)
    (isClosed_eq (by fun_prop) (by fun_prop)) (by simp) ?_ ?_ ?_ ht
  · intro U V h k; rw [add_mul, mul_add, h, k]
  · intro r U h; rw [scale_left, scale_right, h]
  · intro l
    refine ContinuousLinearMap.ext fun x => lp.ext <| funext fun w => ?_
    rw [mul_apply_eq_comp, mul_apply_eq_comp, stringOp_apply, permute_apply,
      permute_apply, stringOp_apply]
    change x (leftMul c (rightMulList w l)) = x (rightMulList (leftMul c w) l)
    induction l generalizing w with
    | nil => rfl
    | cons d l ih => rw [rightMulList_cons, rightMulList_cons, ih, leftMul_rightMul_comm]

private def rootState (T : Op) : ℝ := ⟪Ω, T Ω⟫

private theorem cyclic_letter (c : Fin 4) {U : Op} (hu : U ∈ reducedTreeAlg) :
    rootState (S c * U) = rootState (U * S c) := by
  have he (x : TreeH) : ⟪Ω, S c x⟫ = ⟪Ω, permute (letter true c) x⟫ := by
    rw [Ω, treeBasis_inner, treeBasis_inner, S_apply, permute_apply]
    rfl
  have he' : S c Ω = permute (letter true c) Ω := by
    apply ext_inner_right ℝ
    intro x
    rw [S_symm, letter_symm, he]
  unfold rootState
  rw [mul_apply_eq_comp, he, ← mul_apply_eq_comp, ← left_comm c hu, mul_apply_eq_comp,
    mul_apply_eq_comp, he']

private theorem cyclic {T U : Op} (ht : T ∈ reducedTreeAlg) (hu : U ∈ reducedTreeAlg) :
    rootState (T * U) = rootState (U * T) := by
  refine reduced_induction (P := fun V => rootState (V * U) = rootState (U * V))
    (isClosed_eq (by unfold rootState; fun_prop) (by unfold rootState; fun_prop))
    (by simp) ?_ ?_ ?_ ht
  · intro V W h k
    rw [add_mul, mul_add]
    simp only [rootState, _root_.add_apply, inner_add_right] at *
    rw [h, k]
  · intro r V h
    rw [scale_left, scale_right]
    simp only [rootState, _root_.smul_apply, real_inner_smul_right] at *
    rw [h]
  · intro l
    induction l generalizing U with
    | nil => simp [stringOp]
    | cons c l ih =>
      rw [stringOp, mul_assoc, cyclic_letter c (reducedTreeAlg.mul_mem (string_mem l) hu),
        mul_assoc, ih (reducedTreeAlg.mul_mem hu (S_mem_reduced c)), mul_assoc]

private theorem ortho_cheb (n m : ℕ) :
    quartetTau (chebT n * chebT m) =
      if n = m then (if n = 0 then 1 else 1 / 2) else 0 := by
  have he : quartetTau (chebT n * chebT m) = spine (F₀ (chebT m) Ω) n := by
    rw [← line_inner, line_symm]
    change ⟪Ω, F₀ _ Ω⟫ = _
    rw [map_mul, mul_apply_eq_comp]
  rw [he, spine, line_coord, line_coord]
  by_cases h : n = m
  · subst m
    cases n with
    | zero => norm_num [show α₀ 0 = α₁ 0 from rfl]
    | succ n =>
      have h : α₀ (n + 1) ≠ α₁ (n + 1) := fun e =>
        (by decide : (0 : Fin 4) ≠ 1) (List.cons.inj (congrArg Subtype.val e)).1
      norm_num [h, h.symm]
  · have hne {a b c d : Fin 4} (hab : a ≠ b) (hcd : c ≠ d) :
        altWord hab m ≠ altWord hcd n := by
      intro e
      have he := congrArg (fun w : FreeFourInv => w.val.length) e.symm
      exact h (by simpa [altWord, altWordList_length] using he)
    simp [hne, h]

/-- The two alternating words of each length have the same symbol. -/
def wordSymbol (w : FreeFourInv) : B :=
  if w = α₀ w.val.length ∨ w = α₁ w.val.length then chebT w.val.length else 0

private theorem coord_pairing (w : FreeFourInv) (u : B) :
    F₀ u Ω w = quartetTau (wordSymbol w * u) := by
  have hc := line_cont
  rw [← treeBasis_inner]
  refine cheb_induction (P := fun v => ⟪treeBasis w, F₀ v Ω⟫ =
    quartetTau (wordSymbol w * v)) (isClosed_eq (by fun_prop) (by fun_prop)) ?_ ?_ ?_ u
  · intro f g hf hg
    rw [map_add, _root_.add_apply, inner_add_right, hf, hg, mul_add, map_add]
  · intro r f hf
    rw [map_smul, _root_.smul_apply, real_inner_smul_right, hf, mul_smul_comm, map_smul]
    rfl
  · intro n
    rw [treeBasis_inner, line_coord, wordSymbol]
    have len {a b : Fin 4} {hab : a ≠ b} (h : altWord hab n = w) : w.val.length = n := by
      rw [← h]; exact altWordList_length _ _ _
    by_cases hn : w.val.length = n
    · rw [hn]
      cases n with
      | zero =>
        have he : w = rootWord := Subtype.ext (List.length_eq_zero_iff.mp hn)
        subst w
        norm_num [show α₀ 0 = rootWord from rfl, show α₁ 0 = rootWord from rfl,
          chebT, quartetTau_one]
      | succ n =>
        have h : α₀ (n + 1) ≠ α₁ (n + 1) := fun e =>
          (by decide : (0 : Fin 4) ≠ 1) (List.cons.inj (congrArg Subtype.val e)).1
        by_cases h₀ : α₀ (n + 1) = w
        · subst w; norm_num [h.symm, ortho_cheb]
        by_cases h₁ : α₁ (n + 1) = w
        · subst w; norm_num [h, ortho_cheb]
        simp [h₀, h₁, Ne.symm h₀, Ne.symm h₁]
    · have h₀ : α₀ n ≠ w := fun e => hn (len e)
      have h₁ : α₁ n ≠ w := fun e => hn (len e)
      rw [ite_eq_right h₀, ite_eq_right h₁]
      split <;> simp [ortho_cheb, hn]

theorem string_spineForm (l : List (Fin 4)) :
    SpineForm (stringOp l) (wordSymbol (rightMulList rootWord l)) := by
  intro u v
  rw [line_symm]
  change rootState (F₀ u * (stringOp l * F₀ v)) = _
  rw [cyclic (pairFuncCalc_mem _ _ _ _) (reducedTreeAlg.mul_mem (string_mem l)
    (pairFuncCalc_mem _ _ _ _)), mul_assoc, ← map_mul, rootState, mul_apply_eq_comp,
    Ω, treeBasis_inner, stringOp_apply]
  rw [show treeBasis rootWord = Ω from rfl, coord_pairing]
  congr 1
  ring

/-- The graph of the compression, with its two coordinate projections. -/
def spineGraph : Submodule ℝ (reducedTreeAlg × B) where
  carrier := {p | SpineForm p.1.val p.2}
  zero_mem' := by
    change SpineForm 0 0
    intro u v
    simp
  add_mem' := by
    intro p q hp hq u v
    change ⟪_, (p.1.val + q.1.val) _⟫ = quartetTau (u * (p.2 + q.2) * v)
    rw [_root_.add_apply, inner_add_right, hp u v, hq u v, mul_add, add_mul, map_add]
  smul_mem' := by
    intro r p hp u v
    change ⟪_, (r • p.1.val) _⟫ = quartetTau (u * (r • p.2) * v)
    rw [_root_.smul_apply, real_inner_smul_right, hp u v, mul_smul_comm, smul_mul_assoc,
      map_smul, smul_eq_mul]

def spineSource : spineGraph →ₗ[ℝ] reducedTreeAlg :=
  (LinearMap.fst ℝ _ _).comp spineGraph.subtype

def spineTarget : spineGraph →ₗ[ℝ] B :=
  (LinearMap.snd ℝ _ _).comp spineGraph.subtype

private theorem source_dense : DenseRange spineSource := by
  let R := LinearMap.range (reducedTreeAlg.val.toLinearMap.comp spineSource)
  have hr (l) : stringOp l ∈ R := by
    exact ⟨⟨(⟨stringOp l, string_mem l⟩, _), string_spineForm l⟩, rfl⟩
  intro T
  rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
  change T.val ∈ closure (Subtype.val '' range spineSource)
  rw [← range_comp]
  change T.val ∈ R.topologicalClosure
  exact reduced_induction (P := fun U => U ∈ R.topologicalClosure)
    R.isClosed_topologicalClosure R.topologicalClosure.zero_mem
    (fun _ _ => R.topologicalClosure.add_mem) (fun r _ h => R.topologicalClosure.smul_mem r h)
    (fun l => R.le_topologicalClosure (hr l)) T.property

private theorem graph_bound (p : spineGraph) : ‖spineTarget p‖ ≤ 1 * ‖spineSource p‖ :=
  (SpineForm.bound (T := p.val.1.val) (g := p.val.2) p.property).trans_eq (one_mul _).symm

private theorem extend_graph {A : Type} [NormedRing A] [NormedAlgebra ℝ A]
    (E : Subalgebra ℝ A)
    {D : Type} [AddCommMonoid D] [Module ℝ D] (e : D →ₗ[ℝ] E) (f : D →ₗ[ℝ] B)
    (hd : DenseRange e) (hb : ∀ p, ‖f p‖ ≤ 1 * ‖e p‖) :
    ∃ L : E →L[ℝ] B, ∀ p, L (e p) = f p := by
  let : AddCommGroup D := Module.addCommMonoidToAddCommGroup ℝ
  exact ⟨f.extendOfNorm e, LinearMap.extendOfNorm_eq hd ⟨1, hb⟩⟩

theorem spine_extension :
    ∃ L : reducedTreeAlg →L[ℝ] B, ∀ p, L (spineSource p) = spineTarget p :=
  extend_graph reducedTreeAlg spineSource spineTarget source_dense graph_bound

/-- Contractive extension of the two-ray average. -/
def spineExpect : reducedTreeAlg →L[ℝ] B := spine_extension.choose

theorem spineExpect_form (T : reducedTreeAlg) : SpineForm T.val (spineExpect T) := by
  intro u v
  induction T using source_dense.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih p =>
    rw [spineExpect, spine_extension.choose_spec]
    exact (show SpineForm p.val.1.val p.val.2 from p.property) u v

theorem spineExpect_contractive (T : reducedTreeAlg) : ‖spineExpect T‖ ≤ ‖T‖ :=
  (spineExpect_form T).bound

theorem spineExpect_positive (T : reducedTreeAlg) (h : PosOp T.val) : 0 ≤ ⇑(spineExpect T) :=
  (spineExpect_form T).positive h

theorem spineExpect_eq (T : reducedTreeAlg) {g : B} (h : SpineForm T.val g) :
    spineExpect T = g :=
  spine_extension.choose_spec (⟨(T, g), h⟩ : spineGraph)

theorem spineExpect_pairFuncCalc (u : B) :
    spineExpect ⟨F₀ u, pairFuncCalc_mem 0 1 (by decide) u⟩ = u := by
  apply spineExpect_eq
  exact fun f g => (tau_mul f u g).symm

theorem spineExpect_word (w : FreeFourInv) :
    spineExpect ⟨stringOp w.val, string_mem _⟩ = wordSymbol w := by
  apply spineExpect_eq
  have h := string_spineForm w.val
  rw [rightMulList_root_eq w.property] at h
  exact h

theorem spineExpect_one : spineExpect 1 = 1 := by
  apply spineExpect_eq
  intro u v
  rw [tau_mul, map_one]
  rfl

theorem spineExpect_bimodule (u : B) (T : reducedTreeAlg) (v : B) (U : reducedTreeAlg)
    (h : U.val = F₀ u * T.val * F₀ v) : spineExpect U = u * spineExpect T * v := by
  apply spineExpect_eq
  intro f g
  rw [h, mul_apply_eq_comp, mul_apply_eq_comp, ← line_symm, ← mul_apply_eq_comp,
    ← map_mul, ← mul_apply_eq_comp (F₀ v), ← map_mul, spineExpect_form]
  congr 1
  ring

/-! ## Absolute cosine inversion -/

theorem spineExpect_coeff (T : reducedTreeAlg) (n : ℕ) :
    quartetTau (chebT n * spineExpect T) = spine (T.val Ω) n := by
  have h := spineExpect_form T (chebT n) 1
  rw [map_one, one_apply_eq_self, mul_one, line_inner] at h
  exact h.symm

private def seriesTerm (x : TreeH) (n : ℕ) : B := spine x n • chebT n

private theorem series_summable (x : TreeH) (h : Summable (fourierTerm x 0)) :
    Summable (seriesTerm x) := by
  have hs : Summable (fun n => spine x n) := by
    exact h.congr fun n => by simp [fourierTerm]
  refine Summable.of_norm_bounded hs.norm fun n => ?_
  rw [seriesTerm, norm_smul]
  apply mul_le_of_le_one_right (norm_nonneg _)
  refine ((chebT n).norm_le zero_le_one).mpr fun i => ?_
  rw [chebT_apply, Real.norm_eq_abs]
  exact Real.abs_cos_le_one _

private def lineSeries (x : TreeH) : B :=
  (2 : ℝ) • (∑' n, seriesTerm x n) - x rootWord • (1 : B)

private theorem series_value (x : TreeH) (h : Summable (fourierTerm x 0)) (i : Base) :
    lineSeries x i = symbol x (Real.arccos i) := by
  change 2 * (∑' n, seriesTerm x n) i - x rootWord * 1 = _
  rw [tsum_apply (series_summable x h), mul_one, symbol]
  congr 2
  exact tsum_congr fun n => by
    change spine x n * chebT n i = _
    rw [chebT_apply, fourierTerm]

private theorem series_coeff (x : TreeH) (h : Summable (fourierTerm x 0)) (n : ℕ) :
    quartetTau (chebT n * lineSeries x) = spine x n := by
  let L := quartetTau.comp (ContinuousLinearMap.mul ℝ B (chebT n))
  have he : L (∑' m, seriesTerm x m) =
      spine x n * (if n = 0 then 1 else 1 / 2) := by
    rw [L.map_tsum (series_summable x h), tsum_eq_single n]
    · change quartetTau (chebT n * (spine x n • chebT n)) = _
      rw [mul_smul_comm, map_smul, ortho_cheb, ite_eq_left rfl, smul_eq_mul]
    · intro m hm
      change quartetTau (chebT n * (spine x m • chebT m)) = _
      rw [mul_smul_comm, map_smul, ortho_cheb, ite_eq_right (Ne.symm hm), smul_zero]
  change L (lineSeries x) = _
  rw [lineSeries, map_sub, map_smul, map_smul, he, smul_eq_mul, smul_eq_mul]
  have hL : L 1 = quartetTau (chebT n) := by
    change quartetTau (chebT n * 1) = _
    rw [mul_one]
  rw [hL]
  cases n with
  | zero =>
    rw [chebT, quartetTau_one, ite_eq_left rfl, show spine x 0 = x rootWord by
      change (x rootWord + x rootWord) / 2 = _; ring]
    ring
  | succ n => rw [tau_cheb, ite_eq_right (Nat.succ_ne_zero _)]; ring

private theorem coeff_unique (f g : B)
    (h : ∀ n, quartetTau (chebT n * f) = quartetTau (chebT n * g)) : f = g := by
  have he (u : B) : quartetTau (u * f) = quartetTau (u * g) := by
    refine cheb_induction (P := fun v => quartetTau (v * f) = quartetTau (v * g))
      (isClosed_eq (by fun_prop) (by fun_prop)) ?_ ?_ h u
    · intro a b ha hb
      rw [add_mul, add_mul, map_add, map_add, ha, hb]
    · intro r a ha
      rw [smul_mul_assoc, smul_mul_assoc, map_smul, map_smul, ha]
  have hp : ∀ v : B, 0 ≤ quartetTau (v * (f - g) * v) := by
    intro v
    rw [mul_right_comm, mul_sub, map_sub, he, sub_self]
  have hn : ∀ v : B, 0 ≤ quartetTau (v * (g - f) * v) := by
    intro v
    rw [mul_right_comm, mul_sub, map_sub, he, sub_self]
  ext i
  exact le_antisymm (sub_nonneg.mp (tau_detect _ hn i)) (sub_nonneg.mp (tau_detect _ hp i))

/-- Summability at zero gives uniform absolute convergence of the cosine series. -/
theorem spineExpect_symbol (T : reducedTreeAlg) (h : Summable (fourierTerm (T.val Ω) 0))
    (i : Base) : spineExpect T i = symbol (T.val Ω) (Real.arccos i) := by
  have he : spineExpect T = lineSeries (T.val Ω) :=
    coeff_unique _ _ fun n => (spineExpect_coeff T n).trans (series_coeff _ h n).symm
  rw [he, series_value _ h]

/-! ## The six-by-six operator algebra -/

local notation "QOp" => QuartetH →L[ℝ] QuartetH

def quartetIn (i : Fin 6) : TreeH →L[ℝ] QuartetH :=
  lp.singleContinuousLinearMap ℝ (fun _ : Fin 6 => TreeH) 2 i

def quartetOut (i : Fin 6) : QuartetH →L[ℝ] TreeH :=
  lp.evalCLM ℝ (fun _ : Fin 6 => TreeH) 2 i

def quartetBlock (i j : Fin 6) : (QOp) →L[ℝ] (Op) :=
  { toFun := fun T => (quartetOut i).comp (T.comp (quartetIn j))
    map_add' := by intro U V; rfl
    map_smul' := by intro r T; rfl
    cont := by fun_prop }

theorem quartetBlock_apply (i j : Fin 6) (T : QOp) (x : TreeH) :
    quartetBlock i j T x = T (quartetIn j x) i := rfl

private theorem block_one (i j : Fin 6) :
    quartetBlock i j 1 = if i = j then 1 else 0 := by
  refine ContinuousLinearMap.ext fun x => ?_
  by_cases h : i = j
  · subst i
    rw [ite_eq_left rfl]
    exact lp.single_apply_self (E := fun _ : Fin 6 => TreeH) 2 j x
  rw [ite_eq_right h]
  exact lp.single_apply_ne (E := fun _ : Fin 6 => TreeH) 2 j x h

private theorem block_mul (i j : Fin 6) (U V : QOp) :
    quartetBlock i j (U * V) = ∑ k, quartetBlock i k U * quartetBlock k j V := by
  refine ContinuousLinearMap.ext fun x => ?_
  let y := V (quartetIn j x)
  have he : ∑ k, quartetIn k (y k) = y :=
    (hasSum_fintype _).unique (lp.hasSum_single (by simp) y)
  rw [_root_.sum_apply]
  change quartetOut i (U y) = ∑ k, quartetOut i (U (quartetIn k (y k)))
  rw [← map_sum, ← map_sum, he]

/-- Operators with entries in the reduced real group algebra. -/
def quartetDom : Subalgebra ℝ (QOp) where
  carrier := {T | ∀ i j, quartetBlock i j T ∈ reducedTreeAlg}
  zero_mem' := by intro i j; rw [map_zero]; exact reducedTreeAlg.zero_mem
  one_mem' := by
    intro i j
    rw [block_one]
    split
    · exact reducedTreeAlg.one_mem
    · exact reducedTreeAlg.zero_mem
  add_mem' := by
    intro U V h k i j
    rw [map_add]
    exact reducedTreeAlg.add_mem (h i j) (k i j)
  mul_mem' := by
    intro U V h k i j
    rw [block_mul]
    exact reducedTreeAlg.sum_mem fun l _ => reducedTreeAlg.mul_mem (h i l) (k l j)
  algebraMap_mem' := by
    intro r i j
    rw [Algebra.algebraMap_eq_smul_one, map_smul, block_one]
    apply reducedTreeAlg.smul_mem
    split
    · exact reducedTreeAlg.one_mem
    · exact reducedTreeAlg.zero_mem

theorem quartetDom_closed : IsClosed (quartetDom : Set (QOp)) := by
  have h : IsClosed (reducedTreeAlg : Set (Op)) := Subalgebra.isClosed_topologicalClosure _
  change IsClosed {T | ∀ i j, quartetBlock i j T ∈ reducedTreeAlg}
  simp only [ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun j =>
    h.preimage (quartetBlock i j).continuous

def quartetMean : QuartetH →L[ℝ] TreeH := (1 / 6 : ℝ) • ∑ i, quartetOut i

def quartetDiag : TreeH →L[ℝ] QuartetH := ∑ i, quartetIn i

theorem quartetMean_apply (x : QuartetH) :
    quartetMean x = (1 / 6 : ℝ) • ∑ i, x i := by
  rw [quartetMean, _root_.smul_apply, _root_.sum_apply]
  rfl

theorem quartetDiag_apply (x : TreeH) (i : Fin 6) : quartetDiag x i = x := by
  rw [quartetDiag, _root_.sum_apply, lp.coeFn_sum, Finset.sum_apply]
  simp [quartetIn]

private theorem mean_diag (x : TreeH) : quartetMean (quartetDiag x) = x := by
  rw [quartetMean_apply]
  simp only [quartetDiag_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  norm_num

private theorem mean_in (j : Fin 6) (x : TreeH) :
    quartetMean (quartetIn j x) = (1 / 6 : ℝ) • x := by
  rw [quartetMean_apply]
  simp [quartetIn]

def quartetLift (T : Op) : QOp := quartetDiag.comp (T.comp quartetMean)

theorem quartetLift_apply (T : Op) (x : QuartetH) (i : Fin 6) :
    quartetLift T x i = T (quartetMean x) := quartetDiag_apply _ _

theorem lift_mul (T U : Op) :
    quartetLift T * quartetLift U = quartetLift (T * U) := by
  refine ContinuousLinearMap.ext fun x => ?_
  change quartetDiag (T (quartetMean (quartetDiag (U (quartetMean x))))) = _
  rw [mean_diag]
  rfl

private theorem lift_inner (T : Op) (x y : QuartetH) :
    ⟪x, quartetLift T y⟫ = 6 * ⟪quartetMean x, T (quartetMean y)⟫ := by
  rw [lp.inner_eq_tsum, tsum_fintype]
  simp only [quartetLift_apply, ← sum_inner]
  rw [quartetMean_apply x, real_inner_smul_left]
  ring

theorem quartetBlock_lift (T : Op) (i j : Fin 6) :
    quartetBlock i j (quartetLift T) = (1 / 6 : ℝ) • T := by
  refine ContinuousLinearMap.ext fun x => ?_
  rw [quartetBlock_apply, quartetLift_apply, mean_in, map_smul, _root_.smul_apply]

theorem quartetLift_mem {T : Op} (h : T ∈ reducedTreeAlg) : quartetLift T ∈ quartetDom := by
  intro i j
  rw [quartetBlock_lift]
  exact reducedTreeAlg.smul_mem h _

def quartetP : QOp := quartetLift 1

theorem quartetP_apply (x : QuartetH) (i : Fin 6) :
    quartetP x i = (1 / 6 : ℝ) • ∑ j, x j := by
  rw [quartetP, quartetLift_apply, one_apply_eq_self, quartetMean_apply]

theorem quartetP_proj : quartetP * quartetP = quartetP := by
  rw [quartetP, lift_mul, one_mul]

theorem quartetP_symm : SymOp quartetP := by
  intro x y
  rw [real_inner_comm, quartetP, lift_inner, lift_inner, one_apply_eq_self,
    one_apply_eq_self, real_inner_comm (quartetMean y)]

theorem quartetP_mem : quartetP ∈ quartetDom := quartetLift_mem reducedTreeAlg.one_mem

def quartetRho : treeAlgebra →ₙₐ[ℝ] (QOp) where
  toFun T := quartetLift T.val
  map_zero' := by
    refine ContinuousLinearMap.ext fun x => lp.ext <| funext fun i => ?_
    rw [quartetLift_apply]
    rfl
  map_add' T U := ContinuousLinearMap.ext fun x => lp.ext <| funext fun i => by
    rw [quartetLift_apply, _root_.add_apply, lp.coeFn_add, Pi.add_apply,
      quartetLift_apply, quartetLift_apply]
    rfl
  map_smul' r T := ContinuousLinearMap.ext fun x => lp.ext <| funext fun i => by
    rw [quartetLift_apply, _root_.smul_apply, lp.coeFn_smul, Pi.smul_apply, quartetLift_apply]
    rfl
  map_mul' T U := (lift_mul T.val U.val).symm

theorem quartetRho_order (T U : treeAlgebra) (h : OpLe T.val U.val) :
    OpLe (quartetRho T) (quartetRho U) := by
  intro x
  change ⟪x, quartetLift T.val x⟫ ≤ ⟪x, quartetLift U.val x⟫
  rw [lift_inner, lift_inner]
  exact mul_le_mul_of_nonneg_left (h _) (by norm_num)

/-! ## Block diagonal multiplication -/

def pairAt (i : Fin 6) : B →ₐ[ℝ] (Op) :=
  pairFuncCalc (pairOf i).1 (pairOf i).2 (pairOf_ne i)

theorem pairAt_zero : pairAt 0 = F₀ := rfl

theorem pairAt_bound (u : B) (x : QuartetH) (i : Fin 6) :
    ‖pairAt i u (x i)‖ ≤ ‖(‖u‖ • x : QuartetH) i‖ := by
  change _ ≤ ‖‖u‖ • x i‖
  rw [norm_smul, norm_norm]
  exact ((pairAt i u).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (pairFuncCalc_contractive _ _ _ _) (norm_nonneg _))

def quartetMulBase : B →ₐ[ℝ] (QOp) where
  toFun u := LinearMap.mkContinuous (𝕜 := ℝ)
    { toFun := fun x : QuartetH =>
        (⟨fun i => pairAt i u (x i),
          (lp.memℓp (‖u‖ • x)).mono' (pairAt_bound u x)⟩ : QuartetH)
      map_add' := fun x y => lp.ext <| funext fun i => (pairAt i u).map_add (x i) (y i)
      map_smul' := fun r x => lp.ext <| funext fun i => (pairAt i u).map_smul r (x i) }
    ‖u‖ fun x => (lp.norm_mono (by norm_num) (y := ‖u‖ • x) (pairAt_bound u x)).trans_eq
      (by rw [norm_smul, norm_norm])
  map_one' := ContinuousLinearMap.ext fun x => lp.ext <| funext fun i =>
    congrArg (fun T : Op => T (x i)) (map_one (pairAt i))
  map_zero' := ContinuousLinearMap.ext fun x => lp.ext <| funext fun i =>
    congrArg (fun T : Op => T (x i)) (map_zero (pairAt i))
  map_add' u v := ContinuousLinearMap.ext fun x => lp.ext <| funext fun i =>
    congrArg (fun T : Op => T (x i)) (map_add (pairAt i) u v)
  map_mul' u v := ContinuousLinearMap.ext fun x => lp.ext <| funext fun i =>
    congrArg (fun T : Op => T (x i)) (map_mul (pairAt i) u v)
  commutes' r := ContinuousLinearMap.ext fun x => lp.ext <| funext fun i =>
    congrArg (fun T : Op => T (x i)) ((pairAt i).commutes r)

theorem quartetMulBase_apply (u : B) (x : QuartetH) (i : Fin 6) :
    quartetMulBase u x i = pairAt i u (x i) := rfl

theorem quartetMulBase_contractive (u : B) : ‖quartetMulBase u‖ ≤ ‖u‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x =>
    (lp.norm_mono (by norm_num) (y := ‖u‖ • x) (pairAt_bound u x)).trans_eq
      (by rw [norm_smul, norm_norm])

theorem quartetMulBase_symm (u : B) : SymOp (quartetMulBase u) := by
  intro x y
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  exact tsum_congr fun i => pairFuncCalc_symm _ _ _ u (x i) (y i)

theorem quartetMulBase_pos (u : B) (h : 0 ≤ ⇑u) : PosOp (quartetMulBase u) := by
  intro x
  rw [lp.inner_eq_tsum]
  exact tsum_nonneg fun i => pairFuncCalc_pos _ _ _ u h (x i)

private theorem mul_in (u : B) (i : Fin 6) (x : TreeH) :
    quartetMulBase u (quartetIn i x) = quartetIn i (pairAt i u x) := by
  refine lp.ext <| funext fun j => ?_
  rw [quartetMulBase_apply]
  by_cases h : j = i
  · subst j; simp [quartetIn]
  · simp [quartetIn, h]

theorem quartetMulBase_mem (u : B) : quartetMulBase u ∈ quartetDom := by
  intro i j
  have h : quartetBlock i j (quartetMulBase u) = quartetBlock i j 1 * pairAt j u := by
    refine ContinuousLinearMap.ext fun x => ?_
    rw [quartetBlock_apply, mul_in]
    rfl
  rw [h]
  exact reducedTreeAlg.mul_mem (quartetDom.one_mem i j) (pairFuncCalc_mem _ _ _ _)

private theorem block_sandwich (u : B) (T : QOp) (v : B) :
    quartetBlock 0 0 (quartetMulBase u * T * quartetMulBase v) =
      F₀ u * quartetBlock 0 0 T * F₀ v := by
  refine ContinuousLinearMap.ext fun x => ?_
  rw [quartetBlock_apply, mul_apply_eq_comp, mul_apply_eq_comp, mul_in, quartetMulBase_apply]
  rfl

def block00 : quartetDom →L[ℝ] reducedTreeAlg :=
  ((quartetBlock 0 0).comp quartetDom.toSubmodule.subtypeL).codRestrict
    reducedTreeAlg.toSubmodule fun T => T.property 0 0

theorem block00_val (T : quartetDom) : (block00 T).val = quartetBlock 0 0 T.val := rfl

def quartetE : quartetDom →L[ℝ] B := spineExpect.comp block00

theorem quartetE_positive (T : quartetDom) (h : PosOp T.val) : 0 ≤ ⇑(quartetE T) := by
  apply spineExpect_positive
  intro x
  have hx := h (quartetIn 0 x)
  rw [quartetIn, lp.singleContinuousLinearMap_apply, lp.inner_single_left] at hx
  exact hx

theorem quartetE_bimodule (u : B) (T : quartetDom) (v : B) :
    quartetE (⟨quartetMulBase u, quartetMulBase_mem u⟩ * T *
      ⟨quartetMulBase v, quartetMulBase_mem v⟩) = u * quartetE T * v :=
  spineExpect_bimodule u (block00 T) v _ (block_sandwich u T.val v)

theorem quartetE_one : quartetE 1 = 1 := by
  have he : block00 1 = 1 := by
    apply Subtype.ext
    change quartetBlock 0 0 1 = 1
    rw [block_one, ite_eq_left rfl]
  change spineExpect (block00 1) = 1
  rw [he, spineExpect_one]

theorem quartetE_mass (i : Base) : quartetE ⟨quartetP, quartetP_mem⟩ i = 1 / 6 := by
  have he : block00 ⟨quartetP, quartetP_mem⟩ = (1 / 6 : ℝ) • (1 : reducedTreeAlg) :=
    Subtype.ext (quartetBlock_lift 1 0 0)
  change spineExpect (block00 ⟨quartetP, quartetP_mem⟩) i = _
  rw [he, map_smul, spineExpect_one]
  exact mul_one _

/-! ## The deterministic corner -/

private theorem pair_sum (f : Fin 4 × Fin 4 → ℝ) :
    ∑ i, f (pairOf i) = ∑ p ∈ unorderedPairs, f p := by
  have hi : Function.Injective pairOf := by
    change ∀ ⦃i j : Fin 6⦄, pairOf i = pairOf j → i = j
    decide
  rw [show unorderedPairs = Finset.univ.image pairOf by decide, Finset.sum_image hi.injOn]

private theorem mean_cheb (x : TreeH) (w : FreeFourInv) :
    quartetMean (quartetMulBase baseT₂ (quartetDiag x)) w = treeChebAvg 2 x w := by
  simp only [quartetMean_apply, lp.coeFn_smul, lp.coeFn_sum, Pi.smul_apply, Finset.sum_apply,
    smul_eq_mul, quartetMulBase_apply, quartetDiag_apply, pairAt, ← chebT_two,
    pairFuncCalc_chebT, treeChebAvg]
  exact congrArg ((1 / 6 : ℝ) * ·)
    (pair_sum fun p => chebPairOp p.1 p.2 2 x w)

theorem quartet_compression :
    quartetP * quartetMulBase baseT₂ * quartetP =
      (4 / 3 : ℝ) • (quartetRho (treeCoordinate ^ 2) - (1 / 4 : ℝ) • quartetP) := by
  refine ContinuousLinearMap.ext fun x => lp.ext <| funext fun i =>
    lp.ext <| funext fun w => ?_
  have hp : quartetP x = quartetDiag (quartetMean x) := rfl
  rw [mul_apply_eq_comp, mul_apply_eq_comp, hp, _root_.smul_apply, _root_.sub_apply,
    _root_.smul_apply, hp]
  rw [quartetP, quartetLift_apply, one_apply_eq_self]
  change quartetMean (quartetMulBase baseT₂ (quartetDiag (quartetMean x))) w =
    4 / 3 * (quartetLift (X ^ 2) x i w - 1 / 4 * (quartetDiag (quartetMean x) i w))
  rw [mean_cheb, quartetLift_apply, quartetDiag_apply, sq, mul_apply_eq_comp, X_second]
  ring

def quartetA : QOp :=
  (1 - (qParamB : ℝ)) • (quartetRho (treeCoordinate ^ 2) - (1 / 4 : ℝ) • quartetP)

theorem quartetA_mem : quartetA ∈ quartetDom :=
  quartetDom.smul_mem (quartetDom.sub_mem
    (quartetLift_mem (reducedTreeAlg.pow_mem X_mem_reduced 2))
    (quartetDom.smul_mem quartetP_mem _)) _

theorem quartetA_left : quartetP * quartetA = quartetA := by
  refine ContinuousLinearMap.ext fun x => ?_
  have hl : quartetP * quartetRho (treeCoordinate ^ 2) = quartetRho (treeCoordinate ^ 2) :=
    (lift_mul 1 (X ^ 2)).trans (congrArg quartetLift (one_mul _))
  rw [quartetA, mul_apply_eq_comp, _root_.smul_apply, _root_.sub_apply, _root_.smul_apply,
    map_smul, map_sub, map_smul, ← mul_apply_eq_comp, hl, ← mul_apply_eq_comp, quartetP_proj]

theorem quartetA_symm : SymOp quartetA := by
  have hs : SymOp X := by
    intro x y
    simp only [X, _root_.smul_apply, _root_.sum_apply, real_inner_smul_left,
      real_inner_smul_right, sum_inner, inner_sum, S_symm _ _ _]
  have hq : SymOp (quartetRho (treeCoordinate ^ 2)) := by
    intro x y
    change ⟪quartetLift (X ^ 2) x, y⟫ = ⟪x, quartetLift (X ^ 2) y⟫
    rw [real_inner_comm, lift_inner, lift_inner, sq, mul_apply_eq_comp, mul_apply_eq_comp,
      ← hs, ← hs (quartetMean x), real_inner_comm (X (quartetMean y))]
  intro x y
  simp only [quartetA, _root_.smul_apply, _root_.sub_apply, real_inner_smul_left,
    real_inner_smul_right, inner_sub_left, inner_sub_right, hq x y, quartetP_symm x y]

theorem quartetA_right : quartetA * quartetP = quartetA := by
  refine ContinuousLinearMap.ext fun x => ext_inner_right ℝ fun y => ?_
  rw [mul_apply_eq_comp, quartetA_symm, quartetP_symm, ← mul_apply_eq_comp, quartetA_left,
    quartetA_symm]

/-- Domain membership of the lift forces the original operator into the reduced algebra. -/
theorem quartet_expectation (T : treeAlgebra)
    (h : ∀ φ, Summable (fourierTerm (T.val Ω) φ)) (U : quartetDom)
    (he : U.val = quartetRho T) (i : Base) :
    quartetE U i = (1 / 6) * symbol (T.val Ω) (Real.arccos i) := by
  have h₀ : (block00 U).val = (1 / 6 : ℝ) • T.val := by
    rw [block00_val, he]
    exact quartetBlock_lift T.val 0 0
  have ht : T.val ∈ reducedTreeAlg := by
    have hm := reducedTreeAlg.smul_mem (block00 U).property (6 : ℝ)
    rw [h₀, smul_smul, show (6 : ℝ) * (1 / 6) = 1 by norm_num, one_smul] at hm
    exact hm
  let V : reducedTreeAlg := ⟨T.val, ht⟩
  have hv : block00 U = (1 / 6 : ℝ) • V := Subtype.ext h₀
  change spineExpect (block00 U) i = _
  rw [hv, map_smul]
  change 1 / 6 * spineExpect V i = _
  exact congrArg ((1 / 6 : ℝ) * ·) (spineExpect_symbol V (h 0) i)

/-- The concrete model, with ambient mass one sixth on the diagonal subspace. -/
def quartetConcreteModel : SubordinationModel QuartetH where
  P := quartetP
  A := quartetA
  proj := quartetP_proj
  symP := quartetP_symm
  symA := quartetA_symm
  leftA := quartetA_left
  rightA := quartetA_right
  mulBase := quartetMulBase
  contractive := quartetMulBase_contractive
  symBase := quartetMulBase_symm
  posBase := quartetMulBase_pos
  dom := quartetDom
  closed := quartetDom_closed
  memP := quartetP_mem
  memA := quartetA_mem
  memBase := quartetMulBase_mem
  E := quartetE
  positive := quartetE_positive
  bimodule := quartetE_bimodule
  unital := quartetE_one
  mass := quartetE_mass
  τ := quartetTau
  state_pos := quartetTau_pos
  state_one := quartetTau_one

/-- The bicommutant acts on the diagonal copy of the tree. -/
def quartetConcreteCorner : QuartetCorner quartetConcreteModel where
  ρ := quartetRho
  unit := rfl
  order := quartetRho_order
  deterministic := rfl
  chebyshev := quartet_compression
  expectation := quartet_expectation

theorem exists_separable_quartetCorner :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H) (_ : TopologicalSpace.SeparableSpace H)
      (M : SubordinationModel H), Nonempty (QuartetCorner M) :=
  ⟨QuartetH, inferInstance, inferInstance, quartetH_complete, quartetH_separable,
    quartetConcreteModel, ⟨quartetConcreteCorner⟩⟩

local notation "a₀" => (qParamA : ℝ)
local notation "r₀" => (radius a₀ (qParamW : ℝ))

theorem quartet_concrete_star_formula (i : Base) :
    quartetConcreteModel.starValue (35330 / 100000) quartetD i =
      line r₀ / (3 * a₀ * r₀ * (line r₀ ^ 2 - (i : ℝ) ^ 2)) :=
  quartetConcreteCorner.star_formula i

/-- The remaining hypotheses concern the measure and the identification at infinity. -/
theorem quartet_concrete_edge {μ : Measure ℝ} [IsProbabilityMeasure μ] {K : ℝ}
    (hm : ∀ᵐ x ∂μ, x ∈ Icc (-K) K)
    (he : ∀ᶠ w in atTop, 6 * quartetTau (quartetConcreteCorner.solution w) =
      cauchyTransform μ w) :
    ∀ᵐ x ∂μ, x ≤ 35330 / 100000 :=
  quartet_model_edge quartetConcreteCorner hm he

end Paley.FreeProb
