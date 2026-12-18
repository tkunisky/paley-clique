/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Tree.OuterFiberTest2Engine
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Data.List.TakeWhile
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# The tree and vertex operators on a reduced free product

The tree acts separately on each copy indexed by a tail beginning in the vertex factor.
Changing the first letter gives the decomposition into copies of the vertex space.
Both decompositions include the empty tail.
The unitary `rotate` identifies the two copies of the empty word.

* `precision_coercive` extends the finite tree estimate by density.
 Lax–Milgram gives the bounded inverse used in `inner_representation`.
* `scalar_compression_iff` identifies the exact support condition imposed by
 `VertexAlgebra`. The two matrix laws are `weighted_compression` and
 `semiweight_compression`.
* `Packing.packing_identity` accounts for the two axis sites, four separators and
 two source terms. The cell numbered `m` is translated by the power `-m` of `01`.
* `model_edges` bounds both Rayleigh suprema of the **auxiliary deterministic comparison model**
 (`D₀ = λ X + (3/4)(1 - b) L_{T_2} + r ∑_{k=0}^8 d_k L_{T_k}`, whose vacuum expectation is
 `r d_0 = 0.072570425237`) assuming just the finite Schur checks.
 Bridging the physical centered Mellin operator `B_b + λ X` to this comparison precision `A_*`
 via the conditional resolvent inequality `E_det[H_M(z)⁻¹] ⪯ A_*⁻¹`, as well as the shifted trace
 comparisons with the arithmetic model, remain open obligations outside this module.
-/

public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.Tree.Realization

open MeasureTheory Real Degree8 Quartet
open scoped RealInnerProductSpace Matrix.Norms.Elementwise lp

/-- A Hilbert sum of identical blocks. -/
abbrev Blocks (ι E : Type) [NormedAddCommGroup E] := lp (fun _ : ι => E) 2

/-- Real Hilbert space of reduced tree words. -/
abbrev TreeH := Blocks FreeFourInv ℝ

section Blocks

variable {E F I J : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem block_le (T : E →L[ℝ] E) (x : Blocks I E) (i : I) :
    ‖T (x i)‖ ≤ ‖(‖T‖ • x : Blocks I E) i‖ := by
  change _ ≤ ‖‖T‖ • x i‖
  rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _)]
  exact T.le_opNorm _

/-- Block diagonal amplification. -/
@[expose] def amplify (I : Type) : (E →L[ℝ] E) →ₐ[ℝ] (Blocks I E →L[ℝ] Blocks I E) where
  toFun T := LinearMap.mkContinuous (𝕜 := ℝ)
    { toFun := fun x : Blocks I E =>
        (⟨fun i => T (x i), (lp.memℓp (‖T‖ • x)).mono' (block_le T x)⟩ : Blocks I E)
      map_add' := fun x y => lp.ext <| funext fun i => T.map_add (x i) (y i)
      map_smul' := fun a x => lp.ext <| funext fun i => T.map_smul a (x i) }
    ‖T‖ fun x => by
      refine (lp.norm_mono (y := ‖T‖ • x) (by norm_num) (block_le T x)).trans_eq ?_
      rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _)]
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

theorem amplify_apply (T : E →L[ℝ] E) (x : Blocks I E) (i : I) :
    amplify I T x i = T (x i) := rfl

theorem amplify_symm {T : E →L[ℝ] E} (h : SymOp T) (I : Type) :
    SymOp (amplify I T) := by
  intro x y
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  exact tsum_congr fun i => h (x i) (y i)

theorem amplify_pos {T : E →L[ℝ] E} (h : PosOp T) (I : Type) :
    PosOp (amplify I T) := by
  intro x
  rw [lp.inner_eq_tsum]
  exact tsum_nonneg fun i => h (x i)

theorem amplify_proj {P : E →L[ℝ] E} (h : OrthoProj P) (I : Type) :
    OrthoProj (amplify I P) :=
  ⟨amplify_symm h.symm I, fun x => lp.ext <| funext fun i => h.idem (x i)⟩

/-- Projection onto a pointed factor's vacuum. -/
@[expose] def vacuum (e : E) : E →L[ℝ] E := (innerSL ℝ e).smulRight e

theorem vacuum_apply (e x : E) : vacuum e x = ⟪e, x⟫ • e := rfl

theorem vacuum_proj {e : E} (h : ⟪e, e⟫ = 1) : OrthoProj (vacuum e) := by
  constructor
  · intro x y
    rw [vacuum_apply, vacuum_apply, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm x e, mul_comm]
  · intro x
    rw [vacuum_apply, vacuum_apply, real_inner_smul_right, h, mul_one]

/-- Pull back a representation along an orthogonal identification. -/
@[expose] def transport (U : E ≃ₗᵢ[ℝ] F) : (F →L[ℝ] F) →ₐ[ℝ] (E →L[ℝ] E) where
  toFun T := U.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (T.comp U.toContinuousLinearEquiv.toContinuousLinearMap)
  map_one' := ContinuousLinearMap.ext fun x => U.symm_apply_apply x
  map_mul' S T := ContinuousLinearMap.ext fun x => by
    change U.symm (S (T (U x))) = U.symm (S (U (U.symm (T (U x)))))
    rw [U.apply_symm_apply]
  map_zero' := ContinuousLinearMap.ext fun _ => map_zero U.symm
  map_add' S T := ContinuousLinearMap.ext fun x => map_add U.symm (S (U x)) (T (U x))
  commutes' c := ContinuousLinearMap.ext fun x => by
    change U.symm (c • U x) = c • x
    rw [map_smul, U.symm_apply_apply]

theorem transport_apply (U : E ≃ₗᵢ[ℝ] F) (T : F →L[ℝ] F) (x : E) :
    U (transport U T x) = T (U x) := U.apply_symm_apply _

theorem transport_symm {T : F →L[ℝ] F} (h : SymOp T) (U : E ≃ₗᵢ[ℝ] F) :
    SymOp (transport U T) := by
  intro x y
  rw [← U.inner_map_map (transport U T x), ← U.inner_map_map x, transport_apply,
    transport_apply, h _ _]

theorem transport_pos {T : F →L[ℝ] F} (h : PosOp T) (U : E ≃ₗᵢ[ℝ] F) :
    PosOp (transport U T) := by
  intro x
  rw [← U.inner_map_map x, transport_apply]
  exact h _

theorem transport_proj {P : F →L[ℝ] F} (h : OrthoProj P) (U : E ≃ₗᵢ[ℝ] F) :
    OrthoProj (transport U P) := by
  refine ⟨transport_symm h.symm _, fun x => U.injective ?_⟩
  rw [transport_apply, transport_apply, h.idem]

open scoped Classical in
@[expose] def blockVector (b : HilbertBasis J ℝ E) (p : I × J) : Blocks I E :=
  lp.single 2 p.1 (b p.2)

private lemma blockVector_inner (b : HilbertBasis J ℝ E) (x : Blocks I E) (p : I × J) :
    ⟪blockVector b p, x⟫ = ⟪b p.2, x p.1⟫ := by
  classical
  exact lp.inner_single_left _ _ _

lemma block_orthonormal (I : Type) (b : HilbertBasis J ℝ E) :
    Orthonormal ℝ (blockVector (I := I) b) := by
  classical
  rw [orthonormal_iff_ite]
  rintro ⟨i,j⟩ ⟨i',j'⟩
  rw [blockVector_inner]
  by_cases hi : i = i'
  · subst i'
    simpa [blockVector] using orthonormal_iff_ite.mp b.orthonormal j j'
  · simp [blockVector, hi]

lemma block_total (I : Type) (b : HilbertBasis J ℝ E) :
    (Submodule.span ℝ (Set.range (blockVector (I := I) b)))ᗮ = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  change x = 0
  refine lp.ext <| funext fun i => b.repr.injective ?_
  change b.repr (x i) = b.repr 0
  rw [map_zero]
  refine lp.ext <| funext fun j => ?_
  rw [HilbertBasis.repr_apply_apply, ← blockVector_inner b x (i, j)]
  exact hx _ (Submodule.subset_span (Set.mem_range_self (i, j)))

variable [CompleteSpace E]

/-- Orthonormal basis indexed by a tail and a first letter. -/
@[expose] def blockBasis (I : Type) (b : HilbertBasis J ℝ E) :
    HilbertBasis (I × J) ℝ (Blocks I E) :=
  HilbertBasis.mkOfOrthogonalEqBot (block_orthonormal I b) (block_total I b)

theorem blockBasis_coord (b : HilbertBasis J ℝ E) (x : Blocks I E) (p : I × J) :
    (blockBasis I b).repr x p = ⟪b p.2, x p.1⟫ := by
  rw [HilbertBasis.repr_apply_apply, blockBasis, HilbertBasis.coe_mkOfOrthogonalEqBot,
    blockVector_inner]

end Blocks

section Tree

/-- Standard point masses. -/
@[expose] def treeBasis : HilbertBasis FreeFourInv ℝ TreeH :=
  ⟨LinearIsometryEquiv.refl ℝ TreeH⟩

theorem treeBasis_inner (w : FreeFourInv) (x : TreeH) : ⟪treeBasis w, x⟫ = x w :=
  (treeBasis.repr_apply_apply x w).symm

/-- The orthogonal pullback by a permutation of the vertices. -/
@[expose] def permute (e : Equiv.Perm FreeFourInv) : TreeH →L[ℝ] TreeH :=
  (treeBasis.reindex e.symm).repr.toContinuousLinearEquiv.toContinuousLinearMap

theorem permute_apply (e : Equiv.Perm FreeFourInv) (x : TreeH) (w : FreeFourInv) :
    permute e x w = x (e w) := treeBasis.repr_reindex_apply e.symm x w

theorem permute_inner (e : Equiv.Perm FreeFourInv) (x y : TreeH) :
    ⟪permute e x, permute e y⟫ = ⟪x, y⟫ :=
  (treeBasis.reindex e.symm).repr.inner_map_map x y

/-- Both conventions for a generator. The kernel in `degree8TreeQuad` uses the right one. -/
@[expose] def letter (left : Bool) (c : Fin 4) : Equiv.Perm FreeFourInv :=
  if left then (show Function.Involutive (leftMul c) from leftMul_invol c).toPerm
  else (show Function.Involutive (fun w => rightMul w c) from fun w => rightMul_invol w c).toPerm

theorem letter_sq (l : Bool) (c : Fin 4) (w : FreeFourInv) :
    letter l c (letter l c w) = w := by
  cases l
  · exact rightMul_invol w c
  · exact leftMul_invol c w

theorem letter_involution (l : Bool) (c : Fin 4) :
    permute (letter l c) * permute (letter l c) = 1 := by
  refine ContinuousLinearMap.ext fun x => lp.ext <| funext fun w => ?_
  change permute _ (permute _ x) w = x w
  rw [permute_apply, permute_apply, letter_sq]

theorem letter_symm (l : Bool) (c : Fin 4) : SymOp (permute (letter l c)) := by
  intro x y
  rw [← permute_inner (letter l c) (permute _ x) y]
  change ⟪(permute (letter l c) * permute (letter l c)) x, _⟫ = _
  rw [letter_involution]
  rfl

/-- Four tree generators in the convention of `genOp`. -/
@[expose] def S (c : Fin 4) := permute (letter false c)

theorem S_apply (c : Fin 4) (x : TreeH) (w : FreeFourInv) :
    S c x w = genOp c x w := permute_apply _ _ _

theorem S_involution (c : Fin 4) : S c * S c = 1 := letter_involution false c

theorem S_orthogonal (c : Fin 4) (x y : TreeH) : ⟪S c x, S c y⟫ = ⟪x, y⟫ :=
  permute_inner _ x y

theorem S_symm (c : Fin 4) : SymOp (S c) := letter_symm false c

/-- Pull back by the ordered string of right translations. -/
@[expose] def stringOp : List (Fin 4) → TreeH →L[ℝ] TreeH
  | [] => 1
  | c :: cs => S c * stringOp cs

theorem stringOp_apply (cs : List (Fin 4)) (x : TreeH) (w : FreeFourInv) :
    stringOp cs x w = x (rightMulList w cs) := by
  induction cs generalizing w with
  | nil => rfl
  | cons c cs ih =>
    change S c (stringOp cs x) w = _
    rw [S_apply]
    exact ih _

/-- Sum of the path operators with the exact weights of the branch certificate. -/
@[expose] def shellOp : TreeH →L[ℝ] TreeH :=
  (kernel 0 : ℝ) • 1 + (kernel 1 : ℝ) • (∑ c, S c) +
    ∑ k ∈ Finset.range 7, (kernel (k + 2) : ℝ) •
      ∑ p ∈ Finset.univ.filter (fun p : Fin 4 × Fin 4 => p.1 ≠ p.2),
        stringOp (altWordList p.1 p.2 (k + 2))

/-- Self-adjoint representative of the scaled form used in the variational test. -/
@[expose] def precisionOp : TreeH →L[ℝ] TreeH :=
  ((r : ℝ) / 2) • (shellOp + ContinuousLinearMap.adjoint shellOp)

theorem precision_symm : SymOp precisionOp := by
  intro x y
  simp only [precisionOp, smul_apply, add_apply,
    real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right,
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right, add_comm]

open OuterFiber

/-- Include a finitely supported tree vector in the Hilbert space. -/
@[expose] def embed (u : Test) : TreeH :=
  ∑ w ∈ u.support, lp.single 2 w (u w)

theorem embed_apply (u : Test) (w : FreeFourInv) : embed u w = u w := by
  rw [← treeBasis_inner, embed, inner_sum]
  simpa [treeBasis_inner, Pi.single_apply, Finsupp.mem_support_iff] using
    (show u w = 0 → 0 = u w from Eq.symm)

theorem embed_inner (u : Test) (x : TreeH) :
    ⟪embed u, x⟫ = ∑ w ∈ u.support, u w * x w := by
  simp only [embed, sum_inner, lp.inner_single_left, Real.inner_apply]

theorem embed_norm (u : Test) :
    ⟪embed u, embed u⟫ = ∑ w ∈ u.support, u w ^ 2 := by
  simp only [embed_inner, embed_apply, sq]

theorem shellOp_form (u : Test) : ⟪embed u, shellOp (embed u)⟫ = degree8TreeQuad u := by
  rw [degree8TreeQuad, altKernelQuad_eq_altOp]
  simp only [shellOp, add_apply, smul_apply,
    one_apply_eq_self, sum_apply, inner_add_right,
    real_inner_smul_right, inner_sum, sq, embed_inner, stringOp_apply, S_apply,
    genOp, altOp, embed_apply]

theorem precision_form (u : Test) : ⟪embed u, precisionOp (embed u)⟫ = treeForm u := by
  rw [precisionOp, smul_apply, add_apply,
    real_inner_smul_right, inner_add_right, ContinuousLinearMap.adjoint_inner_right,
    real_inner_comm (embed u), shellOp_form, treeForm]
  ring

theorem embed_dense : DenseRange embed := by
  intro x
  have ht := lp.hasSum_single (p := 2) (by simp) x
  apply mem_closure_of_tendsto ht
  refine Filter.Eventually.of_forall fun s => ?_
  let u := Finsupp.onFinset s (fun w => if w ∈ s then x w else 0)
    (fun w hw => by by_contra hn; simp [hn] at hw)
  refine ⟨u, lp.ext <| funext fun w => ?_⟩
  rw [embed_apply]
  rw [← treeBasis_inner w (∑ i ∈ s, lp.single 2 i (x i)), inner_sum]
  simp [u, treeBasis_inner, Pi.single_apply]

theorem precision_coercive (x : TreeH) :
    ((r : ℝ) * (delta : ℝ)) * ⟪x, x⟫ ≤ ⟪x, precisionOp x⟫ := by
  refine embed_dense.induction_on x (isClosed_le (by fun_prop) (by fun_prop)) ?_
  intro u
  rw [precision_form, embed_norm]
  exact degree8_normalized_tree_coercivity u

theorem precision_pos : PosOp precisionOp := by
  intro x
  exact (mul_nonneg (mul_nonneg degree8_r_pos.le degree8_delta_pos.le)
    (real_inner_self_nonneg)).trans (precision_coercive x)

theorem precision_bilin : IsCoercive ((innerSL ℝ).comp precisionOp) := by
  refine ⟨_, mul_pos degree8_r_pos degree8_delta_pos, fun x => ?_⟩
  change _ ≤ ⟪precisionOp x, x⟫
  rw [precision_symm x x, mul_assoc, ← sq, ← real_inner_self_eq_norm_sq]
  exact precision_coercive x

private lemma equiv_right (U : TreeH ≃L[ℝ] TreeH) (x : TreeH) :
    U (U.symm.toContinuousLinearMap x) = x := U.apply_symm_apply x

private lemma lax_right (T : TreeH →L[ℝ] TreeH) (h : IsCoercive ((innerSL ℝ).comp T))
    (x : TreeH) : T (h.continuousLinearEquivOfBilin.symm.toContinuousLinearMap x) = x := by
  rw [h.unique_continuousLinearEquivOfBilin (f := T _) (fun _ => rfl)]
  exact equiv_right _ x

private lemma lax_inverse (T : TreeH →L[ℝ] TreeH) (h : IsCoercive ((innerSL ℝ).comp T)) :
    ∃ R : TreeH →L[ℝ] TreeH, (∀ x, T (R x) = x) ∧ ∀ x, R (T x) = x := by
  refine ⟨_, lax_right T h, fun x => ?_⟩
  rw [h.unique_continuousLinearEquivOfBilin (v := x) (f := T x) (fun _ => rfl)]
  exact h.continuousLinearEquivOfBilin.symm_apply_apply x

theorem bounded_inverse_exists :
    ∃ R : TreeH →L[ℝ] TreeH, precisionOp * R = 1 ∧ R * precisionOp = 1 := by
  obtain ⟨R, h, k⟩ := lax_inverse _ precision_bilin
  exact ⟨R, ContinuousLinearMap.ext h, ContinuousLinearMap.ext k⟩

/-- The bounded tree resolvent, on the whole Hilbert space. -/
@[expose] def resolvent : TreeH →L[ℝ] TreeH := bounded_inverse_exists.choose

theorem inverse_identities : precisionOp * resolvent = 1 ∧ resolvent * precisionOp = 1 :=
  bounded_inverse_exists.choose_spec

theorem precision_resolvent (x : TreeH) : precisionOp (resolvent x) = x := by
  change (precisionOp * resolvent) x = x
  rw [inverse_identities.1]
  rfl

theorem resolvent_precision (x : TreeH) : resolvent (precisionOp x) = x := by
  change (resolvent * precisionOp) x = x
  rw [inverse_identities.2]
  rfl

end Tree

section Compression

variable {E I : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Compression of any amplified operator, including off-diagonal matrix elements. -/
theorem vacuum_compression {e : E} (he : ⟪e, e⟫ = 1) (T : E →L[ℝ] E)
    (x y : Blocks I E) :
    let P := amplify I (vacuum e)
    ⟪P x, amplify I T (P y)⟫ = ⟪e, T e⟫ * ⟪P x, P y⟫ := by
  intro P
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum, ← tsum_mul_left]
  refine tsum_congr fun i => ?_
  simp only [P, amplify_apply, vacuum_apply, map_smul, real_inner_smul_left,
    real_inner_smul_right, he]
  ring

theorem gram_decomposition (v : Column 2 E) :
    ∃ (n : ℕ) (x : Fin n → Fin 2 → ℝ), ∀ i j, ⟪v i, v j⟫ = ∑ a, x a i * x a j := by
  obtain ⟨n, x, hx⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp
    (Matrix.posSemidef_gram ℝ (fun i => v i))
  refine ⟨n, x, fun i j => ?_⟩
  simpa [Matrix.sum_apply, Matrix.vecMulVec_apply] using congrArg (fun M => M i j) hx

end Compression

section Resolvent

open OuterFiber

/-- Root of a single copy of the tree. -/
@[expose] def Ω : TreeH := treeBasis rootWord

theorem omega_unit : ⟪Ω, Ω⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, show ‖Ω‖ = 1 from treeBasis.orthonormal.1 _, one_pow]

/-- On the single tree, project onto the root and the nonempty words. -/
theorem tree_projections :
    OrthoProj (vacuum Ω) ∧ OrthoProj (1 - vacuum Ω) ∧
      ∀ x : TreeH, ⟪x, (1 - (1 - vacuum Ω)) x⟫ ≤ ⟪x, vacuum Ω x⟫ := by
  have hp := vacuum_proj omega_unit
  refine ⟨hp, ⟨?_, ?_⟩, ?_⟩
  · intro x y
    simp only [sub_apply, one_apply_eq_self, inner_sub_left, inner_sub_right, hp.symm x y]
  · intro x
    simp only [sub_apply, one_apply_eq_self, map_sub, hp.idem, sub_self, sub_zero]
  · intro x
    rw [sub_sub_cancel]

/-- The second source letter. -/
@[expose] def D : TreeH →L[ℝ] TreeH :=
  ((gam : ℝ) / 2) • 1 + ((eta : ℝ) / 4) • ∑ c, S c

theorem D_symm : SymOp D := by
  intro x y
  simp only [D, add_apply, smul_apply, one_apply_eq_self, sum_apply, inner_add_left,
    inner_add_right, real_inner_smul_left, real_inner_smul_right, sum_inner, inner_sum,
    S_symm _ _ _]

/-- The two source columns applied to real coordinates. -/
@[expose] def rhs (x : Fin 2 → ℝ) := x 0 • Ω + x 1 • D Ω

theorem rhs_pairing (x : Fin 2 → ℝ) (u : Test) : ⟪rhs x, embed u⟫ = pairing x u := by
  rw [rhs, inner_add_left, real_inner_smul_left, real_inner_smul_left, D_symm Ω,
    Ω, treeBasis_inner, treeBasis_inner, embed_apply, pairing]
  congr 2
  simp only [D, add_apply, smul_apply, one_apply_eq_self, sum_apply, lp.coeFn_add,
    lp.coeFn_smul, lp.coeFn_sum, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_apply, embed_apply, S_apply, genOp]
  rfl

theorem tree_approximation (x : Fin 2 → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : Test, ⟪rhs x, resolvent (rhs x)⟫ ≤ 2 * pairing x u - treeForm u + ε := by
  let y := rhs x
  let s := {t : TreeH | ⟪y, resolvent y⟫ < 2 * ⟪y, t⟫ - ⟪t, precisionOp t⟫ + ε}
  have hn : s.Nonempty := by
    refine ⟨resolvent y, ?_⟩
    change ⟪y, resolvent y⟫ < 2 * ⟪y, _⟫ - ⟪_, precisionOp _⟫ + ε
    rw [precision_resolvent, real_inner_comm y (resolvent y)]
    linarith
  obtain ⟨u, hu⟩ := embed_dense.exists_mem_open
    (show IsOpen s from isOpen_lt continuous_const (by fun_prop)) hn
  refine ⟨u, ?_⟩
  rw [← precision_form, ← rhs_pairing]
  exact le_of_lt hu

variable {I E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma compressed_pair {e : E} (he : ⟪e, e⟫ = 1)
    (T B : E →L[ℝ] E) (hb : SymOp B) (v : Column 2 (Blocks I E))
    {n : ℕ} {x : Fin n → Fin 2 → ℝ}
    (hx : ∀ i j, ⟪amplify I (vacuum e) (v i), amplify I (vacuum e) (v j)⟫ =
      ∑ a, x a i * x a j) :
    let w := diagAct (amplify I (vacuum e)) v
    let y := sourceRow (amplify I B) w
    ⟪y, amplify I T y⟫ =
      ∑ a, let t := x a 0 • e + x a 1 • B e
           ⟪t, T t⟫ := by
  intro w y
  have ht (L : E →L[ℝ] E) (i j : Fin 2) :
      ⟪w i, amplify I L (w j)⟫ = ⟪e, L e⟫ * ∑ a, x a i * x a j := by
    rw [← hx]
    exact vacuum_compression he L (v i) (v j)
  have hB := amplify_symm hb I
  unfold y sourceRow
  rw [map_add, inner_add_left, inner_add_right, inner_add_right, hB _ _, hB _ _]
  have hm (A L : E →L[ℝ] E) (z : Blocks I E) :
      amplify I A (amplify I L z) = amplify I (A * L) z := rfl
  simp only [hm, ht, mul_apply_eq_comp, ← hb _ _, Finset.mul_sum,
    map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => by ring

/-- The tree vacuum projection in the decomposition over arbitrary tails. -/
@[expose] def treeProj (I : Type) := amplify I (vacuum Ω)

theorem treeProj_ortho (I : Type) : OrthoProj (treeProj I) :=
  amplify_proj (vacuum_proj omega_unit) _

/-- The finite Gram matrix is preserved exactly even when the tails have infinite support. -/
theorem inner_representation (I : Type) :
    InnerRepresentation (treeProj I) (amplify I D) (amplify I resolvent) := by
  intro v w ε hε
  obtain ⟨n, x, hx⟩ := gram_decomposition w
  have hpos : 0 < ε / ((n : ℝ) + 1) := by positivity
  choose u hu using fun a => tree_approximation (x a) hpos
  refine ⟨n, x, u, hx, ?_⟩
  refine (compressed_pair omega_unit resolvent D D_symm v (x := x) hx).le.trans ?_
  refine (Finset.sum_le_sum fun a _ => hu a).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  gcongr
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith

end Resolvent

section Product

variable {J E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

mutual
  /-- Empty word or a centered vertex letter followed by a tree tail. -/
  inductive VertexTail (o : J) where
    | nil
    | cons (j : {j : J // j ≠ o}) (t : TreeTail o)

  /-- Empty word or a nonempty tree word followed by a vertex tail. -/
  inductive TreeTail (o : J) where
    | nil
    | cons (w : {w : FreeFourInv // w ≠ rootWord}) (t : VertexTail o)
end

/-- Read the same basis vector with the vertex letter in front. -/
@[expose] def readVertex (o : J) (p : VertexTail o × FreeFourInv) : TreeTail o × J :=
  if h : p.2 = rootWord then
    match p.1 with
    | .nil => (.nil, o)
    | .cons j t => (t, j.val)
  else (.cons ⟨p.2, h⟩ p.1, o)

open scoped Classical in
/-- Read the same basis vector with the tree letter in front. -/
@[expose] def readTree (o : J) (p : TreeTail o × J) : VertexTail o × FreeFourInv :=
  if h : p.2 = o then
    match p.1 with
    | .nil => (.nil, rootWord)
    | .cons w t => (t, w.val)
  else (.cons ⟨p.2, h⟩ p.1, rootWord)

/-- The empty word has two descriptions, one with each vacuum in front. -/
@[expose] def wordEquiv (o : J) : VertexTail o × FreeFourInv ≃ TreeTail o × J where
  toFun := readVertex o
  invFun := readTree o
  left_inv := by
    classical
    rintro ⟨t, w⟩
    by_cases hw : w = rootWord
    · subst w
      cases t with
      | nil => simp [readTree, readVertex]
      | cons j t => simp [readTree, readVertex, j.property]
    · simp [readTree, readVertex, hw]
  right_inv := by
    classical
    rintro ⟨t, j⟩
    by_cases hj : j = o
    · subst j
      cases t with
      | nil => simp [readTree, readVertex]
      | cons w t => simp [readTree, readVertex, w.property]
    · simp [readTree, readVertex, hj]

/-- Reduced product, in the decomposition into copies of the tree. -/
abbrev ProductH (o : J) := Blocks (VertexTail o) TreeH

variable [CompleteSpace E]

/-- Unitary to the decomposition into copies of the vertex factor. -/
@[expose] def rotate (b : HilbertBasis J ℝ E) (o : J) :
    ProductH o ≃ₗᵢ[ℝ] Blocks (TreeTail o) E :=
  ((blockBasis (VertexTail o) treeBasis).reindex (wordEquiv o)).repr.trans
    (blockBasis (TreeTail o) b).repr.symm

theorem rotate_coord (b : HilbertBasis J ℝ E) (o : J) (x : ProductH o)
    (p : VertexTail o × FreeFourInv) :
    ⟪b (readVertex o p).2, rotate b o x (readVertex o p).1⟫ = x p.1 p.2 := by
  rw [← blockBasis_coord b (rotate b o x) (readVertex o p)]
  change (blockBasis _ b).repr ((blockBasis _ b).repr.symm
    (((blockBasis _ treeBasis).reindex (wordEquiv o)).repr x)) (wordEquiv o p) = _
  rw [LinearIsometryEquiv.apply_symm_apply, HilbertBasis.repr_reindex_apply,
    Equiv.symm_apply_apply, blockBasis_coord, treeBasis_inner]

/-- Projection onto the empty word and words beginning in the tree factor. -/
@[expose] def vertexProj (b : HilbertBasis J ℝ E) (o : J) : ProductH o →L[ℝ] ProductH o :=
  transport (rotate b o) (amplify _ (vacuum (b o)))

omit [CompleteSpace E] in
theorem basis_unit (b : HilbertBasis J ℝ E) (o : J) : ⟪b o, b o⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, b.orthonormal.1, one_pow]

theorem vertexProj_ortho (b : HilbertBasis J ℝ E) (o : J) : OrthoProj (vertexProj b o) :=
  transport_proj (amplify_proj (vacuum_proj (basis_unit b o)) _) _

theorem vertexProj_nonroot (b : HilbertBasis J ℝ E) (o : J) (x : ProductH o)
    (t : VertexTail o) {w : FreeFourInv} (hw : w ≠ rootWord) :
    vertexProj b o x t w = x t w := by
  rw [← rotate_coord b o (vertexProj b o x) (t,w), ← rotate_coord b o x (t,w)]
  simp only [readVertex, hw, ↓reduceDIte, vertexProj, transport_apply, amplify_apply,
    vacuum_apply, real_inner_smul_right, basis_unit, mul_one]

theorem treeProj_coord (I : Type) (x : Blocks I TreeH) (i : I) (w : FreeFourInv) :
    treeProj I x i w = if w = rootWord then x i rootWord else 0 := by
  rw [treeProj, amplify_apply, vacuum_apply, Ω, treeBasis_inner, lp.coeFn_smul,
    Pi.smul_apply, smul_eq_mul, ← treeBasis_inner w (treeBasis rootWord),
    orthonormal_iff_ite.mp treeBasis.orthonormal]
  split <;> simp

private lemma cover_of_fix {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {P Q : F →L[ℝ] F} (hp : OrthoProj P) (hq : OrthoProj Q)
    (h : ∀ x, P (x - Q x) = x - Q x) (x : F) : ⟪x, (1 - Q) x⟫ ≤ ⟪x, P x⟫ := by
  have hn := real_inner_self_nonneg (x := P x - (x - Q x))
  have hh : ⟪x - Q x, x - Q x⟫ = ⟪x, x - Q x⟫ := by
    rw [inner_sub_left, hq.symm, map_sub, hq.idem, sub_self, inner_zero_right, sub_zero]
  rw [inner_sub_left, inner_sub_right, inner_sub_right _ (P x) (x - Q x),
    hp.symm, hp.idem, real_inner_comm (P x) (x - Q x), hp.symm, h, hh] at hn
  change ⟪x, x - Q x⟫ ≤ _
  linarith only [hn]

theorem cover (b : HilbertBasis J ℝ E) (o : J) (x : ProductH o) :
    ⟪x, (1 - vertexProj b o) x⟫ ≤ ⟪x, treeProj (VertexTail o) x⟫ := by
  refine cover_of_fix (treeProj_ortho _) (vertexProj_ortho b o) (fun y => ?_) x
  refine lp.ext <| funext fun t => lp.ext <| funext fun w => ?_
  rw [treeProj_coord]
  split
  · subst w
    rfl
  · rename_i hw
    change 0 = y t w - vertexProj b o y t w
    rw [vertexProj_nonroot b o y t hw, sub_self]

end Product

section Multiplication

/-- A total choice of representative for an interval function, immaterial on the support. -/
@[expose] def clip : ℝ → Set.Icc (-2 : ℝ) 2 := Set.projIcc _ _ (by norm_num)

theorem clip_cont : Continuous clip := continuous_projIcc

theorem clip_eq {x : ℝ} (hx : x ∈ Set.Icc (-2 : ℝ) 2) : clip x = ⟨x, hx⟩ :=
  Set.projIcc_of_mem _ hx

abbrev VertexH (μ : Measure ℝ) := Lp ℝ 2 μ

variable {μ : Measure ℝ}

theorem mul_mem (f : VertexAlgebra) (v : VertexH μ) :
    MemLp (fun t => f (clip t) * v t) 2 μ := by
  refine ((Lp.memLp v).const_smul ‖f‖).of_le
    ((f.continuous.comp clip_cont).aestronglyMeasurable.mul (Lp.memLp v).aestronglyMeasurable) ?_
  filter_upwards with t
  rw [Pi.smul_apply, norm_smul, norm_mul, Real.norm_of_nonneg (norm_nonneg _)]
  exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm _) (norm_nonneg _)

/-- Pointwise multiplication on equivalence classes. -/
@[expose] def mulVector (f : VertexAlgebra) (v : VertexH μ) : VertexH μ :=
  (mul_mem f v).toLp _

theorem mulVector_ae (f : VertexAlgebra) (v : VertexH μ) :
    ∀ᵐ t ∂μ, mulVector f v t = f (clip t) * v t := (mul_mem f v).coeFn_toLp

/-- Bounded multiplication by a continuous function on the spectral interval. -/
@[expose] def multiplier (μ : Measure ℝ) (f : VertexAlgebra) : VertexH μ →L[ℝ] VertexH μ :=
  LinearMap.mkContinuous
    { toFun := mulVector f
      map_add' := by
        intro x y
        change mulVector f (x + y) = mulVector f x + mulVector f y
        apply Lp.ext
        filter_upwards [mulVector_ae f (x + y), mulVector_ae f x, mulVector_ae f y,
          Lp.coeFn_add x y, Lp.coeFn_add (mulVector f x) (mulVector f y)]
          with t h hx hy ha hb
        simp only [h, hb, ha, Pi.add_apply, hx, hy, mul_add]
      map_smul' := by
        intro c x
        change mulVector f (c • x) = c • mulVector f x
        apply Lp.ext
        filter_upwards [mulVector_ae f (c • x), mulVector_ae f x, Lp.coeFn_smul c x,
          Lp.coeFn_smul c (mulVector f x)] with t h hx ha hb
        simp only [h, hb, ha, Pi.smul_apply, hx, smul_eq_mul, mul_left_comm] }
    ‖f‖ fun v => by
      change ‖mulVector f v‖ ≤ _
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [mulVector_ae f v] with t ht
      rw [ht, norm_mul]
      exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm _) (norm_nonneg _)

theorem multiplier_ae (f : VertexAlgebra) (v : VertexH μ) :
    ∀ᵐ t ∂μ, multiplier μ f v t = f (clip t) * v t := mulVector_ae f v

/-- Spectral representation on a single vertex factor. -/
@[expose] def multiplication (μ : Measure ℝ) :
    VertexAlgebra →ₐ[ℝ] (VertexH μ →L[ℝ] VertexH μ) where
  toFun := multiplier μ
  map_one' := by
    refine ContinuousLinearMap.ext fun v => Lp.ext ?_
    change ⇑(multiplier μ 1 v) =ᵐ[μ] ⇑v
    filter_upwards [multiplier_ae 1 v] with t h
    simpa using h
  map_zero' := by
    refine ContinuousLinearMap.ext fun v => Lp.ext ?_
    change ⇑(multiplier μ 0 v) =ᵐ[μ] ⇑(0 : VertexH μ)
    filter_upwards [multiplier_ae 0 v, Lp.coeFn_zero (μ := μ) (p := 2) (E := ℝ)] with t h hz
    rw [h, hz]
    simp
  map_mul' f g := by
    refine ContinuousLinearMap.ext fun v => Lp.ext ?_
    change ⇑(multiplier μ (f * g) v) =ᵐ[μ] ⇑(multiplier μ f (multiplier μ g v))
    filter_upwards [multiplier_ae (f * g) v, multiplier_ae f (multiplier μ g v),
      multiplier_ae g v] with t h ha hb
    simp [h, ha, hb, mul_assoc]
  map_add' f g := by
    refine ContinuousLinearMap.ext fun v => Lp.ext ?_
    change ⇑(multiplier μ (f + g) v) =ᵐ[μ] ⇑(multiplier μ f v + multiplier μ g v)
    filter_upwards [multiplier_ae (f + g) v, multiplier_ae f v, multiplier_ae g v,
      Lp.coeFn_add (multiplier μ f v) (multiplier μ g v)] with t h ha hb hc
    rw [h, hc, Pi.add_apply, ha, hb, add_apply, add_mul]
  commutes' c := by
    refine ContinuousLinearMap.ext fun v => Lp.ext ?_
    change ⇑(multiplier μ (algebraMap ℝ VertexAlgebra c) v) =ᵐ[μ] ⇑(c • v)
    filter_upwards [multiplier_ae (algebraMap ℝ VertexAlgebra c) v,
      Lp.coeFn_smul c v] with t h ha
    exact h.trans ha.symm

theorem multiplication_ae (f : VertexAlgebra) (v : VertexH μ) :
    ∀ᵐ t ∂μ, multiplication μ f v t = f (clip t) * v t := multiplier_ae f v

theorem multiplication_symm (μ : Measure ℝ) (f : VertexAlgebra) :
    SymOp (multiplication μ f) := by
  intro v w
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [multiplication_ae f v, multiplication_ae f w] with t h k
  rw [Real.inner_apply, Real.inner_apply, h, k]
  ring

theorem multiplication_pos (f : VertexAlgebra) (hf : ∀ᵐ t ∂μ, 0 ≤ f (clip t)) :
    PosOp (multiplication μ f) := by
  intro v
  rw [L2.inner_def]
  apply integral_nonneg_of_ae
  filter_upwards [multiplication_ae f v, hf] with t h ht
  rw [Real.inner_apply, h, mul_left_comm]
  exact mul_nonneg ht (mul_self_nonneg _)

theorem multiplication_eq (f g : VertexAlgebra) (h : ∀ᵐ t ∂μ, f (clip t) = g (clip t)) :
    multiplication μ f = multiplication μ g := by
  refine ContinuousLinearMap.ext fun v => Lp.ext ?_
  filter_upwards [multiplication_ae f v, multiplication_ae g v, h] with t hf hg ht
  rw [hf, hg, ht]

end Multiplication

section FreeProduct

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

/-- Vacuum of the probability space. -/
@[expose] def unitVector : VertexH μ := Lp.const 2 μ 1

theorem unitVector_norm : ‖unitVector μ‖ = 1 := by
  rw [unitVector, Lp.norm_const _ _ _ (by norm_num)]
  simp

theorem unitVector_state (f : VertexAlgebra) :
    ⟪unitVector μ, multiplication μ f (unitVector μ)⟫ = ∫ t, f (clip t) ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [multiplication_ae f (unitVector μ), Lp.coeFn_const 2 μ (1 : ℝ)]
    with t h ht
  rw [Real.inner_apply, h, unitVector, ht]
  simp

theorem pointed_basis_exists :
    ∃ (s : Set (VertexH μ)) (b : HilbertBasis s ℝ (VertexH μ)),
      ∃ o : s, b o = unitVector μ := by
  let t := ({unitVector μ} : Set (VertexH μ))
  have ht : Orthonormal ℝ ((↑) : t → VertexH μ) := by
    rw [orthonormal_subsingleton_iff]
    intro i
    rw [show i.val = unitVector μ from i.property, unitVector_norm]
  obtain ⟨s, b, hs, hb⟩ := ht.exists_hilbertBasis_extension
  exact ⟨s, b, ⟨unitVector μ, hs (Set.mem_singleton _)⟩, by rw [hb]⟩

/-- Index set of a Hilbert basis extending the vacuum vector. -/
@[expose] def letters : Set (VertexH μ) := (pointed_basis_exists μ).choose

@[expose] def vertexBasis : HilbertBasis (letters μ) ℝ (VertexH μ) :=
  (pointed_basis_exists μ).choose_spec.choose

@[expose] def emptyLetter : letters μ :=
  (pointed_basis_exists μ).choose_spec.choose_spec.choose

theorem vertexBasis_empty : vertexBasis μ (emptyLetter μ) = unitVector μ :=
  (pointed_basis_exists μ).choose_spec.choose_spec.choose_spec

/-- The real reduced free product of the two pointed Hilbert spaces. -/
abbrev H := ProductH (emptyLetter μ)

/-- First projection, onto words with a trivial initial tree factor. -/
@[expose] def P₁ : H μ →L[ℝ] H μ := treeProj (VertexTail (emptyLetter μ))

/-- Second projection, onto words with a trivial initial vertex factor. -/
@[expose] def P₂ : H μ →L[ℝ] H μ := vertexProj (vertexBasis μ) (emptyLetter μ)

theorem first_proj : OrthoProj (P₁ μ) := treeProj_ortho _

theorem second_proj : OrthoProj (P₂ μ) := vertexProj_ortho _ _

theorem projection_cover (x : H μ) : ⟪x, (1 - P₂ μ) x⟫ ≤ ⟪x, P₁ μ x⟫ :=
  cover (vertexBasis μ) (emptyLetter μ) x

/-- Vertex algebra acting on the full product. -/
@[expose] def Z : VertexAlgebra →ₐ[ℝ] (H μ →L[ℝ] H μ) :=
  (transport (rotate (vertexBasis μ) (emptyLetter μ))).comp
    ((amplify _).comp (multiplication μ))

theorem Z_symm (f : VertexAlgebra) : SymOp (Z μ f) :=
  transport_symm (amplify_symm (multiplication_symm μ f) _) _

theorem coord_symm : SymOp (Z μ vertexCoord) := Z_symm μ _

theorem Z_pos (f : VertexAlgebra) (hf : ∀ᵐ t ∂μ, 0 ≤ f (clip t)) : PosOp (Z μ f) :=
  transport_pos (amplify_pos (multiplication_pos f hf) _) _

theorem Z_compression (f : VertexAlgebra) (x y : H μ) :
    ⟪P₂ μ x, Z μ f (P₂ μ y)⟫ = (∫ t, f (clip t) ∂μ) * ⟪P₂ μ x, P₂ μ y⟫ := by
  let U := rotate (vertexBasis μ) (emptyLetter μ)
  let e := vertexBasis μ (emptyLetter μ)
  let Q := amplify (TreeTail (emptyLetter μ)) (vacuum e)
  have he : ⟪e, e⟫ = 1 := basis_unit _ _
  have hs : ⟪e, multiplication μ f e⟫ = ∫ t, f (clip t) ∂μ := by
    rw [show e = unitVector μ from vertexBasis_empty μ, unitVector_state]
  change ⟪transport U Q x, transport U (amplify _ (multiplication μ f)) (transport U Q y)⟫ =
    _ * ⟪transport U Q x, transport U Q y⟫
  rw [← U.inner_map_map (transport U Q x), ← U.inner_map_map (transport U Q x)
    (transport U Q y), transport_apply, transport_apply, transport_apply, ← hs]
  exact vacuum_compression he _ _ _

theorem scalar_compression (hμ : ∀ᵐ t ∂μ, t ∈ Set.Icc (-2 : ℝ) 2) :
    ScalarCompression (Z μ) (P₂ μ) (fun f => ∫ t, f t ∂μ) := by
  refine ⟨Z_symm μ, fun f hf => Z_pos μ f (ae_of_all _ fun t => hf _), fun f hf x => ?_⟩
  rw [Z_compression]
  congr 1
  apply integral_congr_ae
  filter_upwards [hμ] with t ht
  rw [clip_eq ht]
  rfl

open scoped Classical in
/-- Empty reduced word in the tree decomposition. -/
@[expose] def productVacuum : H μ := lp.single 2 VertexTail.nil Ω

theorem productVacuum_unit : ⟪productVacuum μ, productVacuum μ⟫ = 1 := by
  classical
  rw [productVacuum, lp.inner_single_left, lp.single_apply_self, omega_unit]

open scoped Classical in
theorem rotate_vacuum :
    rotate (vertexBasis μ) (emptyLetter μ) (productVacuum μ) =
      lp.single 2 TreeTail.nil (unitVector μ) := by
  let U := rotate (vertexBasis μ) (emptyLetter μ)
  let y : Blocks (TreeTail (emptyLetter μ)) (VertexH μ) :=
    lp.single 2 TreeTail.nil (unitVector μ)
  have hy : ⟪y, y⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, show ‖y‖ = ‖unitVector μ‖ from
      lp.norm_single (by norm_num) _ _, unitVector_norm, one_pow]
  have he : ⟪y, U (productVacuum μ)⟫ = 1 := by
    rw [show y = lp.single 2 TreeTail.nil (unitVector μ) from rfl,
      lp.inner_single_left, ← vertexBasis_empty μ]
    have h := rotate_coord (vertexBasis μ) (emptyLetter μ) (productVacuum μ)
      (.nil, rootWord)
    have hr : Ω rootWord = 1 := (treeBasis_inner rootWord Ω).symm.trans omega_unit
    exact h.trans (by simp [productVacuum, hr])
  change U (productVacuum μ) = y
  symm
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hy,
    he, U.inner_map_map, productVacuum_unit]
  norm_num

private lemma vacuum_single {E I : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [DecidableEq I] (e : E) (he : ⟪e, e⟫ = 1) (i : I) :
    amplify I (vacuum e) (lp.single 2 i e) = lp.single 2 i e := by
  refine lp.ext <| funext fun j => ?_
  by_cases h : j = i
  · subst j
    rw [amplify_apply, lp.single_apply_self, vacuum_apply, he, one_smul]
  · rw [amplify_apply, lp.single_apply_ne _ _ _ h, map_zero]

theorem productVacuum_fixed :
    P₁ μ (productVacuum μ) = productVacuum μ ∧ P₂ μ (productVacuum μ) = productVacuum μ := by
  classical
  refine ⟨vacuum_single Ω omega_unit VertexTail.nil, ?_⟩
  apply (rotate (vertexBasis μ) (emptyLetter μ)).injective
  rw [P₂, vertexProj, transport_apply, rotate_vacuum, ← vertexBasis_empty μ]
  exact vacuum_single _ (basis_unit _ _) _

/-- Testing the indicator of the exterior detects exactly the obstruction to a law on
the fixed vertex algebra. Its restriction to the interval is the zero function. -/
theorem scalar_compression_iff :
    ScalarCompression (Z μ) (P₂ μ) (fun f => ∫ t, f t ∂μ) ↔
      ∀ᵐ t ∂μ, t ∈ Set.Icc (-2 : ℝ) 2 := by
  refine ⟨fun h => ?_, scalar_compression μ⟩
  let s := Set.Icc (-2 : ℝ) 2
  let f := sᶜ.indicator (1 : ℝ → ℝ)
  have hf : Set.EqOn f (fun _ => 0) s := fun t ht =>
    Set.indicator_of_notMem (by simpa using ht : t ∉ sᶜ) _
  have hc : ContinuousOn f s := continuousOn_const.congr hf
  have hz : vertexFn f hc = 0 := by
    ext t
    exact hf t.property
  have ht := h.trace f hc (productVacuum μ)
  change ⟪_, _⟫ = (∫ t, f t ∂μ) * _ at ht
  rw [(productVacuum_fixed μ).2, productVacuum_unit, mul_one, hz, map_zero, zero_apply,
    inner_zero_right] at ht
  have hs : MeasurableSet s := measurableSet_Icc
  rw [ae_iff]
  exact (measureReal_eq_zero_iff (measure_ne_top μ sᶜ)).mp
    ((integral_indicator_one hs.compl).symm.trans ht.symm)

end FreeProduct

local instance : ContinuousENorm PairMatrix :=
  inferInstanceAs (ContinuousENorm (Fin 2 → Fin 2 → ℝ))

local instance : TopologicalSpace.PseudoMetrizableSpace PairMatrix :=
  inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin 2 → Fin 2 → ℝ))

section MatrixLaw

private lemma compact_integrable {E : Type} [NormedAddCommGroup E]
    (μ : Measure ℝ) [IsFiniteMeasure μ] (g : ℝ → ℝ) (hg : Continuous g)
    {f : Set.Icc (-2 : ℝ) 2 → E} (hc : Continuous f) :
    Integrable (fun t => f (clip (g t))) μ := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact (integrable_const C).mono'
    (hc.comp (clip_cont.comp hg)).aestronglyMeasurable
    (ae_of_all _ fun t => hC _ (Set.mem_univ _))

private lemma matrix_integrable (N : VertexMatrix) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (g : ℝ → ℝ) (hg : Continuous g) :
    Integrable (fun t => vertexMatrixAt N (clip (g t))) μ :=
  compact_integrable μ g hg (f := vertexMatrixAt N)
    (continuous_matrix fun i j => (N i j).continuous)

private lemma matrix_entry (μ : Measure ℝ) [IsFiniteMeasure μ] (N : VertexMatrix)
    (i j : Fin 2) :
    (∫ t, vertexMatrixAt N (clip t) ∂μ) i j = ∫ t, N i j (clip t) ∂μ := by
  let L : PairMatrix →L[ℝ] ℝ :=
    { Matrix.entryLinearMap ℝ ℝ i j with
      cont := (continuous_apply j).comp (continuous_apply i) }
  exact (L.integral_comp_comm (matrix_integrable N μ id continuous_id)).symm

/-- A matrix law need only be identified on continuous representatives of the entries. -/
theorem vertex_compression_of_integral (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {s : Set (Set.Icc (-2 : ℝ) 2)} {τ : (ℝ → PairMatrix) → PairMatrix}
    (hs : ∀ᵐ t ∂μ, clip t ∈ s)
    (hτ : ∀ (N : VertexMatrix) (L : ℝ → PairMatrix),
      (∀ z ∈ s, vertexMatrixAt N z = L z) → τ L = ∫ t, vertexMatrixAt N (clip t) ∂μ) :
    VertexCompression (Z μ) (P₂ μ) s τ := by
  refine ⟨Z_symm μ, fun f hf => Z_pos μ f (hs.mono fun _ ht => hf _ ht), ?_, ?_⟩
  · intro f g he
    have hm := multiplication_eq f g (μ := μ) (hs.mono fun _ ht => he ht)
    simp only [Z, AlgHom.comp_apply, hm]
  · intro N L h v w
    rw [hτ N L h]
    simp only [PiLp.inner_apply, vertexAction, matrixLift,
      inner_sum, real_inner_smul_right, matrix_entry]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Z_compression μ (N i j) (v i) (v j)

/-- Entrywise expectation under any law with the indicated essential support. -/
theorem vertex_compression (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {s : Set (Set.Icc (-2 : ℝ) 2)}
    (hs : ∀ᵐ t ∂μ, t ∈ Set.Icc (-2 : ℝ) 2 ∧ clip t ∈ s) :
    VertexCompression (Z μ) (P₂ μ) s (fun L => ∫ t, L t ∂μ) := by
  apply vertex_compression_of_integral μ (hs.mono fun _ h => h.2)
  intro N L h
  apply integral_congr_ae
  filter_upwards [hs] with t ht
  rw [h _ ht.2, clip_eq ht.1]

theorem dilation_interval : ∀ᵐ t ∂dilationLaw, t ∈ Set.Icc (-2 : ℝ) 2 := by
  filter_upwards [dilation_support] with t ht
  constructor <;> nlinarith

theorem dilation_compression :
    ScalarCompression (Z dilationLaw) (P₂ dilationLaw) (fun f => ∫ t, f t ∂dilationLaw) :=
  scalar_compression _ dilation_interval

/-- Standard semicircle law in the interval integral convention of the certificates. -/
@[expose] def semicircle : Measure ℝ :=
  (volume.restrict (Set.Ioc (-2) 2)).withDensity
    (fun t => ENNReal.ofReal (semicircleDensity t))

theorem semicircle_integral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) :
    (∫ t, f t ∂semicircle) = ∫ t in (-2 : ℝ)..2, semicircleDensity t • f t := by
  rw [semicircle, integral_withDensity_eq_integral_toReal_smul
    continuous_semicircleDensity.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), intervalIntegral.integral_of_le (by norm_num)]
  simp only [ENNReal.toReal_ofReal (semicircleDensity_nonneg _)]

instance : IsProbabilityMeasure semicircle where
  measure_univ := by
    have h := semicircle_integral (fun _ => (1 : ℝ))
    have ht := semicircle_scalar_cauchy_eq 0
    norm_num [integral_const, measureReal_def] at ht h
    have hr : (semicircle Set.univ).toReal = 1 := h.trans ht
    have htop : semicircle Set.univ ≠ ⊤ := by
      intro he
      simp [he] at hr
    rw [← ENNReal.ofReal_toReal htop, hr, ENNReal.ofReal_one]

theorem semicircle_interval : ∀ᵐ t ∂semicircle, t ∈ Set.Icc (-2 : ℝ) 2 := by
  apply (withDensity_absolutelyContinuous _ _).ae_le
  exact (ae_restrict_mem measurableSet_Ioc).mono fun _ h => ⟨h.1.le, h.2⟩

theorem semicircle_compression :
    ScalarCompression (Z semicircle) (P₂ semicircle)
      (fun f => ∫ t in (-2 : ℝ)..2, semicircleDensity t * f t) := by
  have he (f : ℝ → ℝ) :
      (∫ t, f t ∂semicircle) = ∫ t in (-2 : ℝ)..2, semicircleDensity t * f t :=
    semicircle_integral f
  simpa only [he] using scalar_compression _ semicircle_interval

theorem semiweight_compression :
    VertexCompression (Z semicircle) (P₂ semicircle) Set.univ semicircleTrace := by
  have h := vertex_compression semicircle (s := Set.univ)
    (semicircle_interval.mono fun _ ht => ⟨ht, Set.mem_univ _⟩)
  unfold semicircleTrace
  simpa only [semicircle_integral] using h

end MatrixLaw

section Cubic

/-- The unscaled two-branch law in the weighted face test. -/
@[expose] def cubicLaw : Measure ℝ :=
  branchMeasure.map (-rootRight) + branchMeasure.map rootRight

theorem rootRight_continuous : Continuous rootRight := by
  unfold rootRight
  exact Continuous.div (by fun_prop) (by fun_prop) fun _ => by positivity

instance : IsProbabilityMeasure cubicLaw where
  measure_univ := by
    have h := measure_univ (μ := dilationLaw)
    have hc := rootRight_continuous
    have hd : Continuous rightCoord := hc.div_const _
    rw [dilationLaw, add_apply, Measure.map_apply hd.measurable .univ,
      Measure.map_apply hd.neg.measurable .univ, Set.preimage_univ, Set.preimage_univ] at h
    rw [cubicLaw, add_apply, Measure.map_apply hc.neg.measurable .univ,
      Measure.map_apply hc.measurable .univ, Set.preimage_univ, Set.preimage_univ]
    exact h

private lemma signed_root {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    {z : ℝ} (hz : z = -rootRight x ∨ z = rootRight x) :
    z ∈ Set.Icc (-2 : ℝ) 2 ∧ 1 ≤ |z| := by
  obtain ⟨hl, hr⟩ := rootRight_mem hx
  rcases hz with rfl | rfl
  · rw [abs_neg, abs_of_nonneg (by linarith : 0 ≤ rootRight x)]
    exact ⟨⟨by linarith, by linarith⟩, hl⟩
  · rw [abs_of_nonneg (by linarith : 0 ≤ rootRight x)]
    exact ⟨⟨by linarith, hr⟩, hl⟩

theorem cubic_support : ∀ᵐ t ∂cubicLaw, t ∈ Set.Icc (-2 : ℝ) 2 ∧ 1 ≤ |t| := by
  have h : ∀ᵐ t ∂branchMeasure, t ∈ Set.Icc (0 : ℝ) 1 := by
    apply (withDensity_absolutelyContinuous _ _).ae_le
    exact (ae_restrict_mem measurableSet_Ioc).mono fun _ ht => ⟨ht.1.le, ht.2⟩
  have hc := rootRight_continuous
  rw [cubicLaw, ae_add_measure_iff, ae_map_iff hc.neg.measurable.aemeasurable (by measurability),
    ae_map_iff hc.measurable.aemeasurable (by measurability)]
  exact ⟨h.mono fun _ ht => signed_root ht (.inl rfl),
    h.mono fun _ ht => signed_root ht (.inr rfl)⟩

theorem cubic_integral (N : VertexMatrix) :
    (∫ t, vertexMatrixAt N (clip t) ∂cubicLaw) =
      outerRootTrace (fun t => vertexMatrixAt N (clip t)) := by
  have hc := rootRight_continuous
  have hi := matrix_integrable N cubicLaw id continuous_id
  simp only [cubicLaw, integrable_add_measure, id_eq] at hi
  have hm : Measurable rootWeight := by unfold rootWeight rootProb rootRight rootLeft; fun_prop
  rw [cubicLaw, integral_add_measure hi.1 hi.2,
    integral_map hc.neg.measurable.aemeasurable hi.1.aestronglyMeasurable,
    integral_map hc.measurable.aemeasurable hi.2.aestronglyMeasurable,
    ← integral_add (matrix_integrable N branchMeasure _ hc.neg)
      (matrix_integrable N branchMeasure _ hc),
    branchMeasure, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), outerRootTrace,
    intervalIntegral.integral_of_le zero_le_one]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have hw : 0 ≤ rootWeight t :=
    div_nonneg (rootProb_mem ⟨ht.1.le, ht.2⟩).1 (by positivity)
  rw [ENNReal.toReal_ofReal (by positivity)]
  rfl

theorem weighted_compression :
    VertexCompression (Z cubicLaw) (P₂ cubicLaw) {z | 1 ≤ |(z : ℝ)|} outerRootTrace := by
  apply vertex_compression_of_integral
  · filter_upwards [cubic_support] with t ht
    rw [clip_eq ht.1]
    exact ht.2
  intro N L h
  rw [cubic_integral]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le zero_le_one] at ht
  have hn := signed_root ht (.inl rfl)
  have hp := signed_root ht (.inr rfl)
  dsimp only
  rw [clip_eq hn.1, clip_eq hp.1, h ⟨_, hn.1⟩ hn.2, h ⟨_, hp.1⟩ hp.2]

end Cubic

section Precision

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Schur correction for the two sources, written in the order after the swap. -/
@[expose] def correction (B : E →L[ℝ] E) : E →L[ℝ] E :=
  (m2 : ℝ) • 1 + (m1 : ℝ) • B + B * ((m1 : ℝ) • 1 + (m0 : ℝ) • B)

theorem correction_apply (B : E →L[ℝ] E) (x : E) :
    correction B x = sourceRow B (matrixLift (swapPair * outerMatrix * swapPair)
      (sourceCol B x)) := by
  simp [correction, matrixLift, sourceRow, sourceCol, swapPair, outerMatrix,
    Matrix.mul_apply, Fin.sum_univ_two]

theorem correction_symm {B : E →L[ℝ] E} (h : SymOp B) : SymOp (correction B) := by
  intro x y
  simp only [correction, add_apply, smul_apply, one_apply_eq_self, mul_apply_eq_comp, map_add,
    map_smul, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    h _ _]

/-- Recover the zeroth letter by subtracting the Schur correction and the tree precision. -/
@[expose] def zeroth (A B : E →L[ℝ] E) : E →L[ℝ] E :=
  (z : ℝ) • 1 - A - correction B

theorem zeroth_symm {A B : E →L[ℝ] E} (ha : SymOp A) (hb : SymOp B) :
    SymOp (zeroth A B) := by
  intro x y
  simp only [zeroth, sub_apply, smul_apply, one_apply_eq_self, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, ha _ _, correction_symm hb _ _]

theorem zeroth_precision (A B : E →L[ℝ] E) :
    matrixPrecision z (zeroth A B) B outerMatrix = A := by
  funext x
  rw [matrixPrecision, ← correction_apply]
  change (z : ℝ) • x - ((z : ℝ) • x - A x - correction B x) - correction B x = A x
  abel

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

/-- The tree generators acting on the first letter of each reduced product word. -/
@[expose] def generator (c : Fin 4) : H μ →L[ℝ] H μ := amplify _ (S c)

theorem generator_properties (c : Fin 4) :
    SymOp (generator μ c) ∧ generator μ c * generator μ c = 1 ∧
      ∀ x y, ⟪generator μ c x, generator μ c y⟫ = ⟪x, y⟫ := by
  have hs : SymOp (generator μ c) := amplify_symm (S_symm c) _
  have hi : generator μ c * generator μ c = 1 := by
    rw [generator, ← map_mul, S_involution, map_one]
  refine ⟨hs, hi, fun x y => ?_⟩
  rw [hs]
  change ⟪x, (generator μ c * generator μ c) y⟫ = _
  rw [hi]
  rfl

/-- Tree source letter on the free product. -/
@[expose] def D₁ : H μ →L[ℝ] H μ := amplify _ D

/-- Auxiliary degree-eight deterministic self-energy comparison letter `D̃₀` on the free product,
in precision coordinates (`A_* = z I - D̃₀ - ...`). Unlike the manuscript's centered physical first
factor `B_b + λ X`, this comparison letter includes the deterministic self-energy polynomial
`r ∑_{k=0}^8 d_k L_{T_k}` (vacuum expectation `r d_0 = 0.072570425237`). -/
@[expose] def D₀ : H μ →L[ℝ] H μ := zeroth (amplify _ precisionOp) (D₁ μ)

/-- Amplify the bounded inverse on each tree block. -/
@[expose] def inverse : H μ →L[ℝ] H μ := amplify _ resolvent

theorem D₁_symm : SymOp (D₁ μ) := amplify_symm D_symm _

theorem D₀_symm : SymOp (D₀ μ) :=
  zeroth_symm (amplify_symm precision_symm _) (D₁_symm μ)

theorem product_precision :
    matrixPrecision z (D₀ μ) (D₁ μ) outerMatrix = amplify (VertexTail (emptyLetter μ))
      precisionOp :=
  zeroth_precision _ _

theorem product_pos : PosOp (matrixPrecision z (D₀ μ) (D₁ μ) outerMatrix) := by
  rw [product_precision]
  exact amplify_pos precision_pos _

theorem product_right_inverse (x : H μ) :
    matrixPrecision z (D₀ μ) (D₁ μ) outerMatrix (inverse μ x) = x := by
  rw [product_precision]
  exact lp.ext <| funext fun t => precision_resolvent (x t)

theorem product_inner : OuterFiber.InnerRepresentation (P₁ μ) (D₁ μ) (inverse μ) :=
  inner_representation _

/-- The self-adjoint auxiliary free-product comparison operator `D̃₀ + Z(v) D₁ + D₁ Z(v)` tested
by the bordered certificate. Relating the manuscript's physical operator
`B_b + λ X + Z(v) D₁ + D₁ Z(v)` to this comparison operator requires the conditional resolvent
bound `E_det[H_M(z)⁻¹] ⪯ A_*⁻¹`. -/
@[expose] def model : H μ →L[ℝ] H μ :=
  D₀ μ + Z μ vertexCoord * D₁ μ + D₁ μ * Z μ vertexCoord

theorem model_symm : SymOp (model μ) := by
  intro x y
  simp only [model, add_apply, mul_apply_eq_comp, inner_add_left, inner_add_right,
    D₀_symm μ _ _, coord_symm μ _ _, D₁_symm μ _ _]
  ac_rfl

/-- Upper edge in the Rayleigh quotient convention. -/
@[expose] def edge : ℝ :=
  sSup {a : ℝ | ∃ x : H μ, ⟪x, x⟫ = 1 ∧ a = ⟪x, model μ x⟫}

theorem unit_exists : ∃ x : H μ, ⟪x, x⟫ = 1 := ⟨_, productVacuum_unit μ⟩

theorem edge_isLUB : IsLUB {a : ℝ | ∃ x : H μ, ⟪x, x⟫ = 1 ∧ a = ⟪x, model μ x⟫}
    (edge μ) := by
  obtain ⟨x, hx⟩ := unit_exists μ
  apply isLUB_csSup
  · exact ⟨_, x, hx, rfl⟩
  refine ⟨‖model μ‖, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have hn : ‖y‖ = 1 := by
    rw [real_inner_self_eq_norm_sq] at hy
    nlinarith [norm_nonneg y]
  refine (real_inner_le_norm _ _).trans ?_
  simpa only [hn, one_mul, mul_one] using (model μ).le_opNorm y

open OuterFiber

theorem edge_le_of_packing {bits : ℕ → ℕ} (checks : ∀ p ≤ 384, checkSchur p (bits p) = true)
    {label : Label} (packing : PackingIdentity label)
    (law : μ = dilationLaw ∨ μ = semicircle) :
    edge μ ≤ (z : ℝ) := by
  have hlaw : ScalarCompression (Z μ) (P₂ μ) (fun f => ∫ t, f t ∂dilationLaw) ∨
      ScalarCompression (Z μ) (P₂ μ)
        (fun f => ∫ t in (-2 : ℝ)..2, semicircleDensity t * f t) := by
    rcases law with rfl | rfl
    · exact .inl dilation_compression
    · exact .inr semicircle_compression
  apply (edge_isLUB μ).2
  rintro _ ⟨x, hx, rfl⟩
  have h := Degree8.matrix_test (H := H μ) (Ainv := inverse μ) (Z := Z μ)
    (P₁ := P₁ μ) (P₂ := P₂ μ) (D₀ := D₀ μ) (D₁ := D₁ μ)
    (first_proj μ) (second_proj μ) (projection_cover μ)
    (D₀_symm μ) (D₁_symm μ) (product_pos μ) (product_right_inverse μ)
    (hinner_of_checks (Ainv := inverse μ) checks packing (product_inner μ)) hlaw x
  rw [hx, mul_one] at h
  simp only [model, add_apply, mul_apply_eq_comp]
  exact h

end Precision

section Identification

/-- The normalized adjacency operator of the tree. -/
@[expose] def X : TreeH →L[ℝ] TreeH := (1 / 4 : ℝ) • ∑ c, S c

theorem X_coord (x : TreeH) (w : FreeFourInv) :
    X x w = (1 / 4 : ℝ) * ∑ c, x (rightMul w c) := by
  simp only [X, smul_apply, sum_apply, lp.coeFn_smul, lp.coeFn_sum, Pi.smul_apply,
    Finset.sum_apply, smul_eq_mul, S_apply, genOp]

theorem X_first (x : TreeH) (w : FreeFourInv) : X x w = treeChebAvg 1 x w := by
  rw [treeChebAvg_one, X_coord]
  rfl

theorem X_second (x : TreeH) (w : FreeFourInv) :
    X (X x) w = x w / 4 + 3 / 4 * treeChebAvg 2 x w := by
  rw [X_coord, treeChebAvg_ge_two (by decide), Finset.sum_filter, Fintype.sum_prod_type]
  have he (i j : Fin 4) :
      (if i ≠ j then altOp i j 2 x w else 0) =
        x (rightMul (rightMul w i) j) - if i = j then x w else 0 := by
    by_cases h : i = j
    · subst j
      simp [rightMul_invol]
    · rw [ite_eq_left h, ite_eq_right h, sub_zero]
      rfl
  simp only [X_coord, he, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum]
  ring

theorem D_linear (x : TreeH) : D x = ((gam : ℝ) / 2) • x + (eta : ℝ) • X x := by
  simp only [D, X, add_apply, smul_apply, one_apply_eq_self, smul_smul, mul_one_div]

private lemma correction_coord (x : TreeH) (w : FreeFourInv) :
    correction D x w =
      ((m2 : ℝ) + gam * m1 + ((gam : ℝ) ^ 2 + (eta : ℝ) ^ 2) * m0 / 4) * x w +
      (eta : ℝ) * (gam * m0 + 2 * m1 : ℝ) * treeChebAvg 1 x w +
      (eta : ℝ) ^ 2 * m0 * (3 / 4 * treeChebAvg 2 x w) := by
  simp only [correction, add_apply, smul_apply, mul_apply_eq_comp, one_apply_eq_self,
    D_linear, map_add, map_smul, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, X_second, X_first x w]
  ring

private lemma coeff_identity (f : ℕ → ℝ) :
    (z : ℝ) * f 0 - (r : ℝ) * (∑ k ∈ Finset.range 9, (degree8ChebCoeff k : ℝ) * f k) -
      (((m2 : ℝ) + gam * m1 + ((gam : ℝ) ^ 2 + (eta : ℝ) ^ 2) * m0 / 4) * f 0 +
        (eta : ℝ) * (gam * m0 + 2 * m1 : ℝ) * f 1 +
        (eta : ℝ) ^ 2 * m0 * (3 / 4 * f 2)) =
      (lam : ℝ) * f 1 + 3 * (1 - (b : ℝ)) / 4 * f 2 +
      (r : ℝ) * ∑ k ∈ Finset.range 9, (d k : ℝ) * f k := by
  simp only [Finset.sum_range_succ' _ 8, Finset.sum_range_succ' _ 7,
    Finset.sum_range_succ' _ 6, zero_add]
  have ht (k : ℕ) : degree8ChebCoeff (k + 1 + 1 + 1) = -d (k + 1 + 1 + 1) := rfl
  simp only [ht, Rat.cast_neg, neg_mul, Finset.sum_neg_distrib]
  norm_num [degree8ChebCoeff, r, z, gam, eta, m0, m1, m2, lam, b, lam', z', b']
  ring

/-- On a dense set the zeroth letter has the outer polynomial's quadratic form.
This checks the linear and quadratic coefficients independently of the Schur definition. -/
theorem zeroth_tree_form (u : OuterFiber.Test) :
    ⟪embed u, zeroth precisionOp D (embed u)⟫ = ∑ w ∈ u.support, u w *
      ((lam : ℝ) * treeChebAvg 1 u w + 3 * (1 - (b : ℝ)) / 4 * treeChebAvg 2 u w +
        (r : ℝ) * ∑ k ∈ Finset.range 9, (d k : ℝ) * treeChebAvg k u w) := by
  have hu : ⇑(embed u) = ⇑u := funext (embed_apply u)
  rw [zeroth, sub_apply, sub_apply, smul_apply, one_apply_eq_self, inner_sub_right,
    inner_sub_right, real_inner_smul_right, precision_form, OuterFiber.treeForm,
    degree8TreeQuad_eq_treeChebAvg, embed_inner, embed_inner]
  rw [Finset.mul_sum, Finset.mul_sum (a := (r : ℝ)), ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [correction_coord, hu]
  have he := coeff_identity (fun k => treeChebAvg k u w)
  simp only [treeChebAvg_zero] at he
  linear_combination u w * he

theorem D₀_block (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    D₀ μ = amplify (VertexTail (emptyLetter μ)) (zeroth precisionOp D) := by
  simp only [D₀, D₁, zeroth, correction, map_sub, map_add, map_mul, map_smul, map_one]

end Identification

namespace Packing

open OuterFiber
open Paley.Higher.Row13Tree (alternating)

/-- Axis translation by two edges in the positive word direction. -/
@[expose] def period : Equiv.Perm FreeFourInv := letter true 0 * letter true 1

/-- Peel successive pairs of axis edges. The odd singleton 1 is in cell 1 at site 1. -/
@[expose] def address : List (Fin 4) → ℤ × Fin 2
  | [] => (0, 0)
  | [a] => (if a = 0 then 0 else 1, 1)
  | a :: _ :: l => ((address l).1 + if a = 0 then -1 else 1, (address l).2)

/-- Slot number within an attached separator. -/
@[expose] def raySlot (c : Fin 4) : FreeFourInv → Fin 22 :=
  Function.invFun (retainedVertex c)

theorem raySlot_eq (c : Fin 4) (s : Fin 22) : raySlot c (retainedVertex c s) = s :=
  Function.leftInverse_invFun (retainedVertex_injective c) s

/-- A site has two attached branches with 22 slots apiece. -/
@[expose] def branchSlot (a : Fin 2) (c : Fin 4) (s : Fin 22) : Fin 90 :=
  ⟨2 + (2 * a.val + c.val % 2) * 22 + s.val, by omega⟩

@[expose] def slotAt (a : Fin 2) (c : Option (Fin 4)) (u : FreeFourInv) : Fin 90 :=
  match c with
  | none => a.castLE (by decide)
  | some i => branchSlot a i (raySlot i u)

/-- Label of a retained word. Discarded words are filtered before the label is used. -/
@[expose] def label (w : FreeFourInv) : ℤ × Fin 90 :=
  let (p,u) := spineAddress w
  let (m,a) := address p.1
  (m, slotAt a p.2 u)

private def act : List (Fin 4) → FreeFourInv → FreeFourInv
  | [], u => u
  | c :: l, u => leftMul c (act l u)

private lemma act_val (l : List (Fin 4)) (u : FreeFourInv)
    (h : isReduced (l ++ u.val) = true) : (act l u).val = l ++ u.val := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    rw [List.cons_append] at h
    have ht := ih (isReduced_tail h)
    have hb : inBranch c (act l u) := by
      rw [inBranch, ht]
      generalize l ++ u.val = t at h ⊢
      cases t with
      | nil => simp
      | cons d t =>
        simp only [isReduced, Bool.and_eq_true, decide_eq_true_eq] at h
        simpa using h.1.symm
    rw [act, leftMul_inBranch_head hb, ht, List.cons_append]

private lemma act_append (l k : List (Fin 4)) (u : FreeFourInv) :
    act (l ++ k) u = act l (act k u) := by
  induction l <;> simp [act, *]

private lemma address_act (l : List (Fin 4)) (u : FreeFourInv)
    (hl : ∀ c ∈ l, onLine c = true) (hr : isReduced l = true) :
    act l u = (period ^ (-(address l).1)) (act (List.replicate (address l).2.val 0) u) := by
  match l with
  | [] => simp [address, act]
  | [a] =>
    have ha := hl a (by simp)
    simp only [onLine, decide_eq_true_eq] at ha
    rcases ha with rfl | rfl
    · simp [address, act]
    · change leftMul 1 u = (period ^ (-(1 : ℤ))) (leftMul 0 u)
      rw [zpow_neg, zpow_one]
      change _ = leftMul 1 (leftMul 0 (leftMul 0 u))
      rw [leftMul_invol]
  | a :: b :: l =>
    have ha := hl a (by simp)
    have hb := hl b (by simp)
    have ht := address_act l u (fun c hc => hl c (by simp [hc]))
      (isReduced_tail (isReduced_tail hr))
    simp only [onLine, decide_eq_true_eq] at ha hb
    simp only [isReduced, Bool.and_eq_true, decide_eq_true_eq] at hr
    rw [act, act, ht, address]
    dsimp only
    rw [neg_add_rev, zpow_add, Equiv.Perm.mul_apply]
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (hr.1 rfl).elim
    · simp only [↓reduceIte, neg_neg, zpow_one]
      rfl
    · simp only [show (1 : Fin 4) ≠ 0 by decide, ↓reduceIte, zpow_neg, zpow_one]
      rfl
    · exact (hr.1 rfl).elim

private lemma line_data (x : FreeFourInv) :
    (∀ c ∈ (spineAddress x).1.1, onLine c = true) ∧
      isReduced (spineAddress x).1.1 = true := by
  refine ⟨fun c hc => List.mem_takeWhile_imp hc, ?_⟩
  change isReduced (x.val.takeWhile onLine) = true
  obtain ⟨l,h⟩ := x
  change isReduced (l.takeWhile onLine) = true
  induction l with
  | nil => rfl
  | cons c l ih =>
    rw [List.takeWhile_cons]
    split
    · have ht := ih (isReduced_tail h)
      cases l with
      | nil => rfl
      | cons d l =>
        simp only [isReduced, Bool.and_eq_true, decide_eq_true_eq] at h
        rw [List.takeWhile_cons] at ht ⊢
        split at ht <;> rename_i hd
        · rw [ite_eq_left hd]
          exact isReduced_cons_of_ne ht (by simp [h.1])
        · rw [ite_eq_right hd]
          rfl
    · rfl

private lemma reconstruct (x : FreeFourInv) :
    x.val = (spineAddress x).1.1 ++ (spineAddress x).1.2.toList ++ (spineAddress x).2.val := by
  simp only [spineAddress, List.append_assoc]
  have h (l : List (Fin 4)) : l.head?.toList ++ l.tail = l := by cases l <;> rfl
  rw [h, List.takeWhile_append_dropWhile]

private lemma prefix_eq (x : FreeFourInv) :
    (act (spineAddress x).1.1 rootWord).val = (spineAddress x).1.1 := by
  simpa [rootWord] using act_val (spineAddress x).1.1 rootWord (by
    simpa [rootWord] using (line_data x).2)

theorem address_eq_iff (x y : FreeFourInv) :
    address (spineAddress x).1.1 = address (spineAddress y).1.1 ↔
      (spineAddress x).1.1 = (spineAddress y).1.1 := by
  refine ⟨fun h => ?_, congrArg _⟩
  have e : act (spineAddress x).1.1 rootWord = act (spineAddress y).1.1 rootWord := by
    rw [address_act _ _ (line_data x).1 (line_data x).2,
      address_act _ _ (line_data y).1 (line_data y).2, h]
  exact (prefix_eq x).symm.trans ((congrArg Subtype.val e).trans (prefix_eq y))

private def localList (i : Fin 90) : List (Fin 4) :=
  if i.val < 2 then List.replicate i.val 0 else
    let b := (i.val - 2) / 22
    let c : Fin 4 := ⟨2 + b % 2, by omega⟩
    let s : Fin 22 := ⟨(i.val - 2) % 22, by omega⟩
    List.replicate (b / 2) 0 ++ c :: (retainedVertex c s).val

private lemma local_reduced (i : Fin 90) : isReduced (localList i) = true :=
  (show ∀ j, isReduced (localList j) = true by decide +kernel) i

private def localVertex (i : Fin 90) : FreeFourInv := ⟨_, local_reduced i⟩

private lemma local_word (i : Fin 90) : (localVertex i).val.map Fin.val = word i :=
  (show ∀ j, (localVertex j).val.map Fin.val = word j by decide +kernel) i

private lemma local_branch (a : Fin 2) (c : Fin 4) (s : Fin 22) (hc : c = 2 ∨ c = 3) :
    (localVertex (branchSlot a c s)).val =
      List.replicate a.val 0 ++ c :: (retainedVertex c s).val := by
  have e : 2 + (2 * a.val + c.val % 2) * 22 + s.val - 2 =
      (2 * a.val + c.val % 2) * 22 + s.val := by omega
  have hc' : 2 + c.val % 2 = c.val := by omega
  change localList _ = _
  simp only [localList, branchSlot, e, show ¬ 2 + (2 * a.val + c.val % 2) * 22 + s.val < 2
    by omega, ↓reduceIte]
  congr 1
  · congr 1
    omega
  · have he : (⟨2 + ((2 * a.val + c.val % 2) * 22 + s.val) / 22 % 2, by omega⟩ : Fin 4)
        = c := Fin.ext (by dsimp; omega)
    rw [he]
    congr 3
    exact Fin.ext (by dsimp; omega)

private lemma none_tail (x : FreeFourInv) (h : (spineAddress x).1.2 = none) :
    (spineAddress x).2 = rootWord := by
  apply Subtype.ext
  change (x.val.dropWhile onLine).head? = none at h
  change (x.val.dropWhile onLine).tail = []
  rw [List.head?_eq_none_iff.mp h]
  rfl

private lemma local_tail (x : FreeFourInv) (a : Fin 2) (hx : inSpineCells 8 x) :
    (localVertex (slotAt a (spineAddress x).1.2 (spineAddress x).2)).val =
      List.replicate a.val 0 ++ (spineAddress x).1.2.toList ++ (spineAddress x).2.val := by
  cases h : (spineAddress x).1.2 with
  | none =>
    rw [none_tail x h]
    fin_cases a <;> rfl
  | some c =>
    obtain ⟨s, hs⟩ := show (spineAddress x).2 ∈ Set.range (retainedVertex c) by
      rw [range_retainedVertex]
      exact hx c h
    rw [← hs, slotAt, raySlot_eq, local_branch a c s (spineAddress_offLine x h)]
    simp

private lemma act_root (x : FreeFourInv) : act x.val rootWord = x := by
  apply Subtype.ext
  simpa [rootWord] using act_val x.val rootWord (by simpa [rootWord] using x.property)

private lemma reconstruct_act (x : FreeFourInv) :
    x = act (spineAddress x).1.1
      (act (spineAddress x).1.2.toList (spineAddress x).2) := by
  have h := act_root x
  rw [reconstruct x, act_append, act_append, act_root (spineAddress x).2] at h
  exact h.symm

private lemma decode (x : FreeFourInv) (hx : inSpineCells 8 x) :
    x = (period ^ (-(label x).1)) (localVertex (label x).2) := by
  conv_lhs => rw [reconstruct_act x, address_act _ _ (line_data x).1 (line_data x).2]
  apply congrArg ((period ^ (-(label x).1)) : Equiv.Perm FreeFourInv)
  let a := (address (spineAddress x).1.1).2
  rw [← act_root (localVertex (label x).2)]
  change _ = act (localVertex (slotAt a (spineAddress x).1.2 (spineAddress x).2)).val _
  rw [local_tail x a hx, act_append, act_append, act_root (spineAddress x).2]

theorem label_inj : Set.InjOn label {x | inSpineCells 8 x} := by
  intro x hx y hy he
  exact (decode x hx).trans (by rw [he, ← decode y hy])

/-! ### Tree entries and the two-color distance test -/

private def W (x y : FreeFourInv) : ℝ :=
  (r : ℝ) * altKernelEntry (fun k => (kernel k : ℝ)) x y

private lemma W_symm (x y : FreeFourInv) : W x y = W y x := by
  rw [W, W, altKernelEntry_symm]

private lemma strip_left (c : Fin 4) (x y : FreeFourInv) :
    treeStrip (leftMul c x).val (leftMul c y) = treeStrip x.val y := by
  by_cases h : inBranch c x
  · rw [leftMul_inBranch_head h, treeStrip, leftMul_invol]
  · have hx : x.val.head? = some c := not_not.mp h
    obtain ⟨l, hl⟩ := x
    cases l with
    | nil => contradiction
    | cons d l =>
      obtain rfl : d = c := Option.some.inj hx
      simp [leftMul, treeStrip]

private lemma W_left (c : Fin 4) (x y : FreeFourInv) :
    W (leftMul c x) (leftMul c y) = W x y := by
  simp only [W, altKernelEntry, strip_left]

private lemma W_act (l : List (Fin 4)) (x y : FreeFourInv) :
    W (act l x) (act l y) = W x y := by
  induction l with
  | nil => rfl
  | cons c l ih => rw [act, act, W_left, ih]

private lemma W_period (m : ℤ) (x y : FreeFourInv) :
    W ((period ^ m) x) ((period ^ m) y) = W x y := by
  induction m using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    exact (W_left 0 _ _).trans ((W_left 1 _ _).trans ih)
  | pred n ih =>
    rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg, zpow_one, Equiv.Perm.mul_apply,
      Equiv.Perm.mul_apply]
    exact (W_left 1 _ _).trans ((W_left 0 _ _).trans ih)

private def mask (l : List (Fin 4)) := Paley.Higher.Row13Tree.letters (l.map Fin.val)

private lemma mask_lt (l : List (Fin 4)) : mask l < 2 ^ 4 := by
  induction l with
  | nil => decide
  | cons c l ih =>
    change (1 <<< c.val) ||| mask l < 2 ^ 4
    apply Nat.or_lt_two_pow _ ih
    fin_cases c <;> decide

private lemma mask_bit (l : List (Fin 4)) (c : Fin 4) :
    (mask l).testBit c.val = true ↔ c ∈ l := by
  induction l with
  | nil => simp [mask, Paley.Higher.Row13Tree.letters]
  | cons d l ih =>
    change ((1 <<< d.val) ||| mask l).testBit c.val = true ↔ _
    rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_eq_true,
      decide_eq_true_eq, ih, List.mem_cons, Fin.val_inj, eq_comm (a := d)]

private def good (m : ℕ) : Bool :=
  let n := m &&& (m - 1)
  n &&& (n - 1) == 0

private lemma good_mask (l k : List (Fin 4)) :
    good (mask l ||| mask k) = true ↔ twoColors (l.reverse ++ k) := by
  have h : ∀ m : Fin 16, good m.val = true ↔ ∃ a b : Fin 4, a ≠ b ∧
      ∀ c : Fin 4, m.val.testBit c.val = true → c = a ∨ c = b := by decide +kernel
  simpa only [twoColors, List.mem_append, List.mem_reverse, Nat.testBit_or, Bool.or_eq_true,
    mask_bit] using h ⟨_, Nat.or_lt_two_pow (mask_lt l) (mask_lt k)⟩

private lemma strip_apart (x y : FreeFourInv)
    (h : ∀ a, x.val.head? = some a → inBranch a y) :
    (treeStrip x.val y).val = x.val.reverse ++ y.val := by
  obtain ⟨l, hl⟩ := x
  induction l generalizing y with
  | nil => rfl
  | cons a l ih =>
    have hy := h a rfl
    have ht : ∀ b, l.head? = some b → inBranch b (leftMul a y) := by
      intro b hb
      cases l with
      | nil => contradiction
      | cons c l =>
        obtain rfl : c = b := Option.some.inj hb
        simp only [isReduced, Bool.and_eq_true, decide_eq_true_eq] at hl
        simp [inBranch, leftMul_inBranch_head hy, hl.1]
    change (treeStrip l (leftMul a y)).val = (a :: l).reverse ++ y.val
    rw [ih _ (isReduced_tail hl) ht, leftMul_inBranch_head hy]
    simp

private lemma weight_zero (k : ℕ) (h : 8 < k) : weight k = 0 := by
  obtain ⟨n,rfl⟩ : ∃ n, k = n + 9 := ⟨k - 9, by omega⟩
  simp [weight, kernel, d]

private lemma distance_apart (l k : List (Fin 4))
    (h : ∀ c, l.head? = some c → k.head? ≠ some c) :
    distance (l.map Fin.val) (k.map Fin.val) =
      if good (mask l ||| mask k) then l.length + k.length else 9 := by
  cases l with
  | nil =>
    cases k <;> simp [distance, good, mask, Paley.Higher.Row13Tree.letters]
  | cons a l =>
    cases k with
    | nil => simp [distance, good, mask, Paley.Higher.Row13Tree.letters]
    | cons b k =>
      have hn : a.val ≠ b.val := fun e => h a rfl (by rw [Fin.ext e]; rfl)
      simp [distance, hn, good, mask, Paley.Higher.Row13Tree.letters, Nat.add_assoc,
        Nat.add_comm, Nat.add_left_comm,
        show 2 + (l.length + k.length) = 1 + (1 + (l.length + k.length)) by omega]

private lemma distance_weight (x y : FreeFourInv) :
    (weight (distance (x.val.map Fin.val) (y.val.map Fin.val)) : ℝ) = W x y := by
  have apart (u v : FreeFourInv) (h : ∀ c, u.val.head? = some c → inBranch c v) :
      (weight (distance (u.val.map Fin.val) (v.val.map Fin.val)) : ℝ) = W u v := by
    rw [distance_apart _ _ h, W, altKernelEntry]
    simp only [strip_apart u v h, List.length_append, List.length_reverse, good_mask]
    by_cases hc : twoColors (u.val.reverse ++ v.val)
    · rw [ite_eq_left hc]
      by_cases hl : u.val.length + v.val.length ≤ 8
      · simp [weight, hc, hl]
      · simp [weight_zero _ (by omega : 8 < u.val.length + v.val.length), hl]
    · simp [hc, weight_zero 9 (by decide)]
  obtain ⟨l, hl⟩ := x
  induction l generalizing y with
  | nil => exact apart _ _ (by simp)
  | cons a l ih =>
    obtain ⟨k, hk⟩ := y
    cases k with
    | nil => exact apart _ _ (fun _ _ => rootWord_inBranch _)
    | cons b k =>
      by_cases h : a = b
      · subst b
        have he := W_left a ⟨a :: l, hl⟩ ⟨a :: k, hk⟩
        simp only [leftMul, ↓reduceDIte] at he
        rw [← he]
        simp only [List.map_cons, distance, beq_self_eq_true, ↓reduceIte]
        exact ih ⟨k, isReduced_tail hk⟩ (isReduced_tail hl)
      · exact apart _ _ (by simp [inBranch, Ne.symm h])

/-! ### Interactions across cells

After a translation by a positive number of periods, at most the initial zero can cancel.
A surviving path containing both axis colors cannot contain either attachment color.
-/

private def path (k : ℕ) := altWordList 0 1 (2 * k)

private lemma path_succ (k : ℕ) : path (k + 1) = 0 :: 1 :: path k := by
  rw [path, Nat.mul_succ]
  rfl

private lemma path_length (k : ℕ) : (path k).length = 2 * k := altWordList_length ..

private lemma path_word (k : ℕ) : (path k).map Fin.val = alternating 0 1 (2 * k) := by
  have aux (n : ℕ) : (altWordList 0 1 n).map Fin.val = alternating 0 1 n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [altWordList_succ_right, List.map_append, ih, alternating, alternating,
        List.range_succ, List.map_append, List.map_singleton, List.map_singleton]
      split <;> rfl
  exact aux _

private lemma local_head (i : Fin 90) :
    inBranch 1 (localVertex i) ∧
    ((localVertex i).val.head? = some 0 ↔ i.val = 1 ∨ 46 ≤ i.val) ∧
    ((localVertex i).val.tail.head? ≠ some 1 ∨ (localVertex i).val.head? ≠ some 0) ∧
    (2 ≤ i.val → 2 ∈ (localVertex i).val ∨ 3 ∈ (localVertex i).val) :=
  (show ∀ j : Fin 90, inBranch 1 (localVertex j) ∧
    ((localVertex j).val.head? = some 0 ↔ j.val = 1 ∨ 46 ≤ j.val) ∧
    ((localVertex j).val.tail.head? ≠ some 1 ∨ (localVertex j).val.head? ≠ some 0) ∧
    (2 ≤ j.val → 2 ∈ (localVertex j).val ∨ 3 ∈ (localVertex j).val)
    by decide +kernel) i

private lemma period_val (i : Fin 90) (k : ℕ) :
    ((period ^ k) (localVertex i)).val = path k ++ (localVertex i).val := by
  induction k with
  | zero => rw [pow_zero]; rfl
  | succ k ih =>
    have h : inBranch 1 ((period ^ k) (localVertex i)) := by
      rw [inBranch, ih]
      cases k with
      | zero => exact (local_head i).1
      | succ k => simp [path_succ]
    rw [pow_succ', Equiv.Perm.mul_apply, path_succ]
    change (leftMul 0 (leftMul 1 _)).val = _
    rw [leftMul_inBranch_head (leftMul_mem_inBranch_of_ne (by decide : (1 : Fin 4) ≠ 0) h),
      leftMul_inBranch_head h, ih]
    rfl

private lemma colors_axis {l : List (Fin 4)} (h : twoColors l)
    (h0 : 0 ∈ l) (h1 : 1 ∈ l) : 2 ∉ l ∧ 3 ∉ l := by
  obtain ⟨a, b, _, hc⟩ := h
  have ha := hc 0 h0
  have hb := hc 1 h1
  constructor
  · intro h2
    have := hc 2 h2
    omega
  · intro h3
    have := hc 3 h3
    omega

private lemma W_data {x y : FreeFourInv} (h : W x y ≠ 0)
    (hd : ∀ c, x.val.head? = some c → inBranch c y) :
    twoColors (x.val.reverse ++ y.val) ∧ x.val.length + y.val.length ≤ 8 := by
  simp only [W, altKernelEntry, strip_apart x y hd, List.length_append,
    List.length_reverse] at h
  split at h
  · assumption
  · simp at h

private lemma lag_bounds (i j : Fin 90) (k : ℕ)
    (h : W (localVertex i) ((period ^ (k + 1)) (localVertex j)) ≠ 0) :
    k < 4 ∧ ((i.val < 2 ∧ j.val < 2) ∨
      k = 0 ∧ (i.val = 1 ∨ 46 ≤ i.val) ∧ j.val < 46) := by
  let u := localVertex i
  let v := (period ^ (k + 1)) (localVertex j)
  have hv : v.val = 0 :: 1 :: (path k ++ (localVertex j).val) := by
    unfold v
    rw [period_val, path_succ]
    rfl
  have both {l : List (Fin 4)} (hc : twoColors l) (h0 : 0 ∈ l) (h1 : 1 ∈ l)
      (hu : ∀ c, c = 2 ∨ c = 3 → c ∈ u.val → c ∈ l)
      (hj : ∀ c ∈ (localVertex j).val, c ∈ l) : i.val < 2 ∧ j.val < 2 := by
    obtain ⟨ha,hb⟩ := colors_axis hc h0 h1
    constructor
    · by_contra! hi
      exact ((local_head i).2.2.2 hi).elim
        (fun e => ha (hu 2 (.inl rfl) e)) (fun e => hb (hu 3 (.inr rfl) e))
    · by_contra! hj'
      exact ((local_head j).2.2.2 hj').elim (fun e => ha (hj 2 e)) (fun e => hb (hj 3 e))
  change W u v ≠ 0 at h
  by_cases h0 : u.val.head? = some 0
  · have hu : (leftMul 0 u).val = u.val.tail := by
      generalize u = x at h0 ⊢
      obtain ⟨l, hl⟩ := x
      cases l with
      | nil => contradiction
      | cons a l =>
        obtain rfl : a = 0 := Option.some.inj h0
        simp [leftMul]
    have hv' : (leftMul 0 v).val = 1 :: (path k ++ (localVertex j).val) := by
      generalize hL : (1 : Fin 4) :: (path k ++ (localVertex j).val) = l at hv ⊢
      generalize v = y at hv ⊢
      obtain ⟨_, hy⟩ := y
      cases hv
      simp [leftMul]
    rw [← W_left 0] at h
    have hd : ∀ c, (leftMul 0 u).val.head? = some c → inBranch c (leftMul 0 v) := by
      have hh : u.val.tail.head? ≠ some 1 := (local_head i).2.2.1.resolve_right (not_not.mpr h0)
      simp only [hu, inBranch, hv', List.head?_cons, ne_eq, Option.some.injEq]
      rintro c hc rfl
      exact hh hc
    obtain ⟨hc, hl⟩ := W_data h hd
    rw [hu, hv'] at hc hl
    simp only [List.length_cons, List.length_append, path_length] at hl
    refine ⟨by omega, ?_⟩
    by_cases hz : k = 0 ∧ j.val < 46
    · exact .inr ⟨hz.1, (local_head i).2.1.mp h0, hz.2⟩
    have hm : (0 : Fin 4) ∈ path k ++ (localVertex j).val := by
      cases k with
      | succ k => simp [path_succ]
      | zero =>
        have hh := (local_head j).2.1.mpr (Or.inr (by omega))
        exact List.mem_append_right _ (List.mem_of_mem_head? (by rw [hh]; simp))
    refine Or.inl (both hc (by simp [hm])
      (by simp) ?_ (fun c h => by simp [h]))
    intro c hne hmem
    have ht : c ∈ u.val.tail := by
      generalize u.val = l at h0 hmem ⊢
      cases l with
      | nil => contradiction
      | cons d l =>
        obtain rfl : d = 0 := Option.some.inj h0
        exact (List.mem_cons.mp hmem).resolve_left (by omega)
    simp [ht]
  · have hd : ∀ c, u.val.head? = some c → inBranch c v := by
      simp only [inBranch, hv, List.head?_cons, ne_eq, Option.some.injEq]
      rintro c hc rfl
      exact h0 hc
    obtain ⟨hc, hl⟩ := W_data h hd
    rw [hv] at hc hl
    simp only [List.length_cons, List.length_append, path_length] at hl
    refine ⟨by omega, Or.inl (both hc (by simp) (by simp) ?_ ?_)⟩
    · intro c _ hm
      simp [hm]
    · intro c hm
      simp [hm]

private lemma shift_eq (i j : Fin 90) (k : ℕ) :
    (shift k i j : ℝ) = W (localVertex i) ((period ^ (k + 1)) (localVertex j)) := by
  rw [shift, ite_eq_right (by omega), ite_eq_right (by omega)]
  split
  · rw [← distance_weight, period_val, List.map_append, path_word, local_word, local_word]
  · rename_i h
    rw [Rat.cast_zero]
    symm
    by_contra hn
    exact h (lag_bounds i j k hn).2

/-! ### Only retained vertices can interact across a branch cut -/

private lemma offLine_head (l : List (Fin 4)) (v : FreeFourInv) (c : Fin 4)
    (hl : ∀ a ∈ l, onLine a = true) (hr : isReduced l = true)
    (hv : v.val.head? = some c) (hc : onLine c = false) :
    (spineAddress (act l v)).1 = (l, some c) := by
  have he : (act l v).val = l ++ v.val := by
    apply act_val
    induction l with
    | nil => exact v.property
    | cons d l ih =>
      rw [List.cons_append]
      apply isReduced_cons_of_ne (ih (fun a ha => hl a (by simp [ha])) (isReduced_tail hr))
      intro a t he
      cases l with
      | nil =>
        simp only [List.nil_append] at he
        rw [he, List.head?_cons, Option.some.injEq] at hv
        subst a
        intro he
        exact Bool.false_ne_true (hc.symm.trans (he ▸ hl d (by simp)))
      | cons b l =>
        simp only [List.cons_append, List.cons.injEq] at he
        simp only [isReduced, Bool.and_eq_true, decide_eq_true_eq] at hr
        exact he.1 ▸ hr.1
  simp only [spineAddress, he, Prod.mk.injEq]
  clear he hr
  induction l with
  | nil =>
    generalize v.val = k at hv ⊢
    cases k with
    | nil => contradiction
    | cons a k =>
      obtain rfl : a = c := Option.some.inj hv
      simp [hc]
  | cons d l ih =>
    have ht := ih (fun a ha => hl a (by simp [ha]))
    simp [hl d (by simp), ht]

private lemma act_strip (l : List (Fin 4)) (y : FreeFourInv) :
    act l (treeStrip l y) = y := by
  induction l generalizing y with
  | nil => rfl
  | cons d l ih => rw [treeStrip, act, ih, leftMul_invol]

private lemma alternate {l : List (Fin 4)} {a b : Fin 4}
    (hl : isReduced l = true) (hb : l.head? ≠ some b)
    (h : ∀ c ∈ l, c = a ∨ c = b) : l = altWordList a b l.length := by
  induction l generalizing a b with
  | nil => rfl
  | cons c l ih =>
    obtain rfl : c = a := (h c (by simp)).resolve_right (fun he => hb (by simp [he]))
    have ht : l.head? ≠ some c := by
      cases l with
      | nil => simp
      | cons d l =>
        simp only [isReduced, Bool.and_eq_true, decide_eq_true_eq] at hl
        simpa using hl.1.symm
    exact congrArg (List.cons c) (ih (isReduced_tail hl) ht
      (fun d hd => (h d (List.mem_cons_of_mem _ hd)).symm))

private lemma crossing {u v : FreeFourInv} {c : Fin 4} (hu : inBranch c u)
    (hv : inBranch c v) (h : W (leftMul c u) v ≠ 0) : isRetained c 8 u := by
  have hd : ∀ a, (leftMul c u).val.head? = some a → inBranch a v := by
    simpa [leftMul_inBranch_head hu] using hv
  obtain ⟨⟨a,b,hn,hb⟩, hl⟩ := W_data h hd
  rw [leftMul_inBranch_head hu, List.length_cons] at hl
  rw [leftMul_inBranch_head hu] at hb
  have hc := hb c (by simp)
  have hf (d : Fin 4) (hm : d ∈ u.val) := hb d (by simp [hm])
  by_cases he : u.val = []
  · exact .inl (Subtype.ext he)
  have hp := List.length_pos_iff.mpr he
  rcases hc with rfl | rfl
  · exact .inr ⟨b, _, hn.symm, hp, by omega, alternate u.property hu (fun d hd => (hf d hd).symm)⟩
  · exact .inr ⟨a, _, hn, hp, by omega, alternate u.property hu hf⟩

private lemma kept_of_cross (x y : FreeFourInv) (h : W x y ≠ 0)
    (hy : (spineAddress y).1 ≠ (spineAddress x).1) : inSpineCells 8 x := by
  intro c hc
  have ho : onLine c = false := by
    rcases spineAddress_offLine x hc with rfl | rfl <;> decide
  let l := (spineAddress x).1.1
  let v := treeStrip l y
  have hv : act l v = y := act_strip _ _
  have hb : inBranch c v := by
    intro he
    have hk := offLine_head l v c (line_data x).1 (line_data x).2 he ho
    rw [hv] at hk
    exact hy (hk.trans (Prod.ext rfl hc.symm))
  refine crossing (spineAddress_inBranch x hc) hb ?_
  have he := reconstruct_act x
  rw [hc] at he
  rw [← W_act l, hv]
  rw [show act l (leftMul c (spineAddress x).2) = x from he.symm]
  exact h

/-! ### Entrywise comparison with the real Toeplitz kernel -/

private def K (l : ℤ) (i j : ℕ) : ℝ :=
  if l = 0 then (base i j : ℝ)
  else if l.natAbs ≤ 4 then
    if 0 < l then (shift (l.natAbs - 1) i j : ℝ) else (shift (l.natAbs - 1) j i : ℝ)
  else 0

private lemma K_symm (l : ℤ) (i j : ℕ) : K l i j = K (-l) j i := by
  rcases lt_trichotomy l 0 with h | rfl | h
  · simp [K, h.ne, h.not_gt, h]
  · simp [K, base, min_comm, max_comm]
  · simp [K, h.ne', h, h.not_gt]

private lemma K_pos (l : ℤ) (hl : 0 < l) (i j : Fin 90) :
    K l i j = W (localVertex i) ((period ^ l) (localVertex j)) := by
  obtain ⟨k,rfl⟩ : ∃ k : ℕ, l = ((k + 1 : ℕ) : ℤ) := ⟨l.toNat - 1, by omega⟩
  rw [K, ite_eq_right hl.ne', Int.natAbs_natCast, zpow_natCast]
  split
  · rw [Nat.add_sub_cancel, shift_eq]
  · rename_i h
    symm
    by_contra hn
    exact h (lag_bounds i j k hn).1

private lemma K_remote (x y : FreeFourInv) (hx : inSpineCells 8 x) (hy : inSpineCells 8 y)
    (h : (label y).1 < (label x).1) :
    K ((label x).1 - (label y).1) (label x).2 (label y).2 = W x y := by
  rw [K_pos _ (sub_pos.mpr h) (label x).2 (label y).2]
  conv_rhs => rw [decode x hx, decode y hy]
  rw [← W_period (label x).1 ((period ^ (-(label x).1)) _),
    ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← zpow_add, ← zpow_add, add_neg_cancel,
    zpow_zero, Equiv.Perm.one_apply, sub_eq_add_neg]

private def attached (i j : Fin 90) : Prop :=
  2 ≤ i.val ∧ 2 ≤ j.val ∧ (i.val - 2) / 22 = (j.val - 2) / 22

private lemma K_separate (i j : Fin 90) (h : ¬ attached i j) :
    K 0 i j = W (localVertex i) (localVertex j) := by
  have aux (u v : Fin 90) (hle : u.val ≤ v.val) (hn : ¬ attached u v) :
      K 0 u v = W (localVertex u) (localVertex v) := by
    unfold attached at hn
    rw [K, ite_eq_left rfl, base, min_eq_left hle, max_eq_right hle, upper,
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ← distance_weight, local_word, local_word]
  rcases le_total i.val j.val with hle | hle
  · exact aux i j hle h
  · rw [K_symm, neg_zero, W_symm]
    exact aux j i hle (by unfold attached at *; omega)

private def retainedW (s t : Fin 22) : ℝ :=
  (r : ℝ) * Degree8.S s t + if s = t then (r : ℝ) * (delta : ℝ) else 0

private lemma retainedW_symm (s t : Fin 22) : retainedW s t = retainedW t s := by
  have hs : Degree8.S t s = Degree8.S s t := by
    simpa using degree8_branchStiffness_posDef.isHermitian.apply s t
  simp only [retainedW, hs, eq_comm (a := s) (b := t)]

private lemma K_same (a : Fin 2) (c : Fin 4) (s t : Fin 22) :
    K 0 (branchSlot a c s) (branchSlot a c t) = retainedW s t := by
  have aux (u v : Fin 22) (hle : u.val ≤ v.val) :
      K 0 (branchSlot a c u) (branchSlot a c v) = retainedW u v := by
    let i := (branchSlot a c u).val
    let j := (branchSlot a c v).val
    have hi : i ≤ j := by unfold i j branchSlot; dsimp; omega
    have hj : j < 90 := (branchSlot a c v).isLt
    have he : 2 ≤ i ∧ (i - 2) / 22 = (j - 2) / 22 := by
      unfold i j branchSlot; dsimp; omega
    have hu : (i - 2) % 22 = u.val := by unfold i branchSlot; dsimp; omega
    have hv : (j - 2) % 22 = v.val := by unfold j branchSlot; dsimp; omega
    have heq : i = j ↔ u = v := by
      rw [Fin.ext_iff]
      unfold i j branchSlot
      dsimp
      omega
    change K 0 i j = _
    rw [K, ite_eq_left rfl, base, min_eq_left hi, max_eq_right hi, upper,
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left he, hu, hv, retainedW]
    by_cases e : u = v <;> simp [heq, branch, loss, Degree8.S, e]
  rcases le_total s.val t.val with h | h
  · exact aux s t h
  · rw [K_symm, neg_zero, retainedW_symm]
    exact aux t s h

private lemma match_slots (x y : FreeFourInv) (he : (label x).1 = (label y).1)
    (ha : attached (label x).2 (label y).2) :
    (spineAddress x).1 = (spineAddress y).1 ∧ (spineAddress x).1.2 ≠ none := by
  let a := address (spineAddress x).1.1
  let b := address (spineAddress y).1.1
  change a.1 = b.1 at he
  change attached (slotAt a.2 (spineAddress x).1.2 (spineAddress x).2)
    (slotAt b.2 (spineAddress y).1.2 (spineAddress y).2) at ha
  cases hx : (spineAddress x).1.2 with
  | none =>
    rw [hx] at ha
    simp only [slotAt, attached, Fin.val_castLE] at ha
    omega
  | some c =>
    cases hy : (spineAddress y).1.2 with
    | none =>
      rw [hy] at ha
      simp only [slotAt, attached, Fin.val_castLE] at ha
      omega
    | some d =>
      have hc := spineAddress_offLine x hx
      have hd := spineAddress_offLine y hy
      rw [hx, hy] at ha
      simp only [attached, slotAt, branchSlot] at ha
      have he' : a.2 = b.2 := by omega
      refine ⟨Prod.ext ((address_eq_iff x y).mp (Prod.ext he he')) ?_, by simp⟩
      rw [hx, hy]
      congr 1
      omega

private lemma K_cross (x y : FreeFourInv) (hx : inSpineCells 8 x) (hy : inSpineCells 8 y)
    (h : ¬ ((spineAddress x).1 = (spineAddress y).1 ∧ (spineAddress x).1.2 ≠ none)) :
    K ((label x).1 - (label y).1) (label x).2 (label y).2 = W x y := by
  rcases lt_trichotomy (label x).1 (label y).1 with he | he | he
  · rw [K_symm, neg_sub, K_remote y x hy hx he, W_symm]
  · rw [he, sub_self, K_separate _ _ (fun ha => h (match_slots x y he ha))]
    conv_rhs => rw [decode x hx, decode y hy, he, W_period]
  · exact K_remote x y hx hy he

open scoped Classical in
private def newW (c : Fin 4) (u v : FreeFourInv) : ℝ :=
  if isRetained c 8 u ∧ isRetained c 8 v then retainedW (raySlot c u) (raySlot c v) else 0

private def oldBlock (p : SpineKey) (u v : FreeFourInv) : ℝ :=
  match p.2 with
  | none => 0
  | some _ => W u v

private def newBlock (p : SpineKey) (u v : FreeFourInv) : ℝ :=
  match p.2 with
  | none => 0
  | some c => newW c u v

private def sameBlock (B : SpineKey → FreeFourInv → FreeFourInv → ℝ)
    (x y : FreeFourInv) : ℝ :=
  if (spineAddress x).1 = (spineAddress y).1 then
    B (spineAddress x).1 (spineAddress x).2 (spineAddress y).2 else 0

open scoped Classical in
private def packedW (x y : FreeFourInv) : ℝ :=
  if inSpineCells 8 x ∧ inSpineCells 8 y then
    K ((label x).1 - (label y).1) (label x).2 (label y).2 else 0

private lemma W_same (x y : FreeFourInv) (h : (spineAddress x).1 = (spineAddress y).1) :
    W x y = W (spineAddress x).2 (spineAddress y).2 := by
  conv_lhs => rw [reconstruct_act x, reconstruct_act y, h, W_act, W_act]

private lemma packed_pair (x y : FreeFourInv) :
    packedW x y = W x y - sameBlock oldBlock x y + sameBlock newBlock x y := by
  classical
  by_cases h : (spineAddress x).1 = (spineAddress y).1 ∧ (spineAddress x).1.2 ≠ none
  · obtain ⟨he, hn⟩ := h
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp hn
    have hd : (spineAddress y).1.2 = some c := he ▸ hc
    rw [W_same x y he, sameBlock, sameBlock, ite_eq_left he, ite_eq_left he, oldBlock,
      newBlock, hc]
    simp only [sub_self, zero_add, newW, packedW]
    have hkept (z : FreeFourInv) (hz : (spineAddress z).1.2 = some c) :
        inSpineCells 8 z ↔ isRetained c 8 (spineAddress z).2 := by
      simp [inSpineCells, spineKept, hz]
    simp only [hkept x hc, hkept y hd]
    split
    · simp only [label, he, hd, sub_self, slotAt, K_same]
    · rfl
  · have hz (B : SpineKey → FreeFourInv → FreeFourInv → ℝ)
        (hb : ∀ p : SpineKey, p.2 = none → ∀ u v, B p u v = 0) :
        sameBlock B x y = 0 := by
      rw [sameBlock]
      split
      · rename_i he
        exact hb _ (by by_contra hn; exact h ⟨he, hn⟩) _ _
      · rfl
    rw [hz oldBlock (by intros p hp u v; simp [oldBlock, hp]),
      hz newBlock (by intros p hp u v; simp [newBlock, hp]), sub_zero, add_zero, packedW]
    split
    · rename_i hxy
      exact K_cross x y hxy.1 hxy.2 h
    · rename_i hxy
      symm
      by_contra hw
      have hne : (spineAddress x).1 ≠ (spineAddress y).1 := by
        intro he
        have hn : (spineAddress x).1.2 = none := by by_contra hn; exact h ⟨he, hn⟩
        exact hxy (by simp [inSpineCells, spineKept, ← he, hn])
      exact hxy ⟨kept_of_cross x y hw hne.symm,
        kept_of_cross y x (by rw [W_symm]; exact hw) hne⟩

/-! ### Sum the entrywise comparison over finitely supported vectors -/

private def quad (A : FreeFourInv → FreeFourInv → ℝ) (v : Test) :=
  ∑ x ∈ v.support, ∑ y ∈ v.support, v x * v y * A x y

private lemma quad_W (v : Test) : quad W v = treeForm v := by
  simp only [quad, W, treeForm, degree8TreeQuad, altKernelQuad, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private lemma piece_sum (v : Test) (g : SpineKey → FreeFourInv → ℝ → ℝ) :
    (spinePieces v).sum (fun p u => u.sum (g p)) =
      ∑ w ∈ v.support, g (spineAddress w).1 (spineAddress w).2 (v w) := by
  rw [spinePieces, Finsupp.sum_curry_index, Finsupp.sum_mapDomain_index_inj spineAddress_injective]
  rfl

private lemma quad_piece (B : SpineKey → FreeFourInv → FreeFourInv → ℝ) (v : Test) :
    quad (sameBlock B) v = (spinePieces v).sum (fun p u => quad (B p) u) := by
  let f := fun (p : SpineKey) (u : FreeFourInv) (a : ℝ) =>
    ∑ y ∈ v.support, a * v y *
      (if p = (spineAddress y).1 then B p u (spineAddress y).2 else 0)
  change (∑ x ∈ v.support, f (spineAddress x).1 (spineAddress x).2 (v x)) = _
  rw [← piece_sum v f]
  unfold Finsupp.sum
  refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun u _ => ?_
  let a := spinePieces v p u
  let g := fun (q : SpineKey) (w : FreeFourInv) (b : ℝ) =>
    a * b * (if p = q then B p u w else 0)
  change (∑ y ∈ v.support, g (spineAddress y).1 (spineAddress y).2 (v y)) = _
  rw [← piece_sum v g]
  unfold Finsupp.sum
  rw [Finset.sum_eq_single_of_mem p hp]
  · simp [g, a]
  · intro q _ hq
    simp [g, Ne.symm hq]

private lemma quad_old (v : Test) : quad (sameBlock oldBlock) v = (spinePieces v).sum original := by
  rw [quad_piece]
  unfold Finsupp.sum
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold original branchBlock
  cases h : p.2 with
  | none => simp [quad, oldBlock, h]
  | some c =>
    have he : oldBlock p = W := by funext x y; simp [oldBlock, h]
    dsimp only
    rw [he, quad_W]

private lemma sum_slots (c : Fin 4) (v : Test) (F : FreeFourInv → ℝ)
    (hv : ∀ u, v u = 0 → F u = 0) (hk : ∀ u, ¬ isRetained c 8 u → F u = 0) :
    ∑ u ∈ v.support, F u = ∑ s, F (retainedVertex c s) := by
  let A := Finset.univ.image (retainedVertex c)
  have he : ∑ u ∈ A, F u = ∑ s, F (retainedVertex c s) :=
    Finset.sum_image (retainedVertex_injective c).injOn
  rw [← he]
  trans ∑ u ∈ v.support ∩ A, F u
  · symm
    refine Finset.sum_subset Finset.inter_subset_left fun u hu hn => hk u ?_
    intro h
    have hr : u ∈ Set.range (retainedVertex c) := by rw [range_retainedVertex]; exact h
    exact hn (Finset.mem_inter.mpr ⟨hu, by simpa [A] using hr⟩)
  · refine Finset.sum_subset Finset.inter_subset_right fun u hu hn => hv u ?_
    exact Finsupp.notMem_support_iff.mp fun hm => hn (Finset.mem_inter.mpr ⟨hm, hu⟩)

private lemma newW_slots (c : Fin 4) (v : Test) :
    quad (newW c) v =
      ∑ s, ∑ t, v (retainedVertex c s) * v (retainedVertex c t) * retainedW s t := by
  unfold quad
  rw [sum_slots c v _ (by intro u hu; simp [hu]) (by intro u hu; simp [newW, hu])]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [sum_slots c v _ (by intro u hu; simp [hu]) (by intro u hu; simp [newW, hu])]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [newW, (retainedVertex_mem c s).2, (retainedVertex_mem c t).2,
    and_self, ↓reduceIte, raySlot_eq]

private lemma kept_sq (p : SpineKey) (v : Test) {c : Fin 4} (hc : p.2 = some c) :
    keptSq 8 p v = ∑ s, v (retainedVertex c s) ^ 2 := by
  classical
  have he (x : FreeFourInv) : spineKept 8 p x ↔ isRetained c 8 x := by
    simp [spineKept, hc]
  simp only [keptSq, Finsupp.sum, he]
  rw [sum_slots c v _ (by intro u hu; simp [hu]) (by intro u hu; simp [hu])]
  exact Finset.sum_congr rfl fun s _ => ite_eq_left (retainedVertex_mem c s).2

private lemma quad_new (v : Test) :
    quad (sameBlock newBlock) v = (spinePieces v).sum replacement := by
  rw [quad_piece]
  unfold Finsupp.sum
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold replacement retainedBlock
  cases h : p.2 with
  | none => simp [quad, newBlock, h]
  | some c =>
    have he : newBlock p = newW c := by funext x y; simp [newBlock, h]
    dsimp only
    rw [he, newW_slots, kept_sq p _ h]
    simp only [retainedW, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, degree8RetainedQuad,
      Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    · exact Finset.sum_congr rfl fun _ _ => by ring

private lemma packed_quad (v : Test) :
    quad packedW v =
      treeForm v - (spinePieces v).sum original + (spinePieces v).sum replacement := by
  rw [← quad_W, ← quad_old, ← quad_new]
  simp only [quad, packed_pair, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]

/-! ### The two source columns

Pairing a packed vector with a test function separates the two border coordinates
from the negative of the retained tree vector. Apply this identity in each argument
of the Toeplitz form.
-/

private def sample (u : Cells) (f : ℤ → Fin 92 → ℝ) : ℝ :=
  u.sum fun m z => ∑ i, (z i).re * f m i

private def ports (x : Fin 2 → ℝ) (f : ℤ → Fin 92 → ℝ) : ℝ :=
  x 0 / (gauge : ℝ) * f 0 (right 0) + x 1 * f 0 (right 1)

open scoped Classical in
private def sites (v : Test) (f : ℤ → Fin 92 → ℝ) : ℝ :=
  ∑ w ∈ v.support with inSpineCells 8 w, v w * f (label w).1 (left (label w).2)

private lemma sample_spine (v : Test) (f : ℤ → Fin 92 → ℝ) :
    (spineCells 8 label v).sum (fun m z => ∑ i, (z i).re * f m (left i)) = sites v f := by
  classical
  let u := v.filter (inSpineCells 8)
  have hu : (u.support : Set FreeFourInv) ⊆ {w | inSpineCells 8 w} :=
    fun _ hw => (Finset.mem_filter.mp hw).2
  let a := u.mapDomain label
  rw [spineCells, Finsupp.sum_mapRange_index (by simp)]
  have he (m : ℤ) (z : Fin 90 →₀ ℝ) :
      (∑ i, (z i : ℂ).re * f m (left i)) = z.sum (fun i b => b * f m (left i)) := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp
  change a.curry.sum (fun m z => ∑ i, (z i : ℂ).re * f m (left i)) = _
  simp_rw [he]
  rw [Finsupp.sum_curry_index a (fun m i b => b * f m (left i))]
  unfold Finsupp.sum a
  rw [Finsupp.mapDomain_support_of_injOn u (label_inj.mono hu),
    Finset.sum_image (label_inj.mono hu)]
  change _ = ∑ w ∈ u.support, v w * f (label w).1 (left (label w).2)
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [Finsupp.mapDomain_apply' _ u hu label_inj (hu hw)]
  exact congrArg (· * f _ _) (Finsupp.filter_apply_pos _ _ (hu hw))

private lemma sample_pack (x : Fin 2 → ℝ) (v : Test) (f : ℤ → Fin 92 → ℝ) :
    sample (pack label x v) f = ports x f - sites v f := by
  let e := finSumFinEquiv (m := 90) (n := 2)
  have split_sum (g : Fin 92 → ℝ) :
      ∑ i, g i = (∑ i, g (left i)) + ∑ j, g (right j) := by
    rw [← Equiv.sum_comp e g, Fintype.sum_sum_type]
    rfl
  have hl (i : Fin 90) : e.symm (left i) = Sum.inl i := e.symm_apply_apply (Sum.inl i)
  have hr (i : Fin 2) : e.symm (right i) = Sum.inr i := e.symm_apply_apply (Sum.inr i)
  have hs (m : ℤ) (z : Fin 90 → ℂ) :
      (∑ i, ((Sum.elim (-z) (0 : Fin 2 → ℂ) ∘ e.symm) i).re * f m i) =
        -(∑ i, (z i).re * f m (left i)) := by
    rw [split_sum]
    simp [hl, hr]
  have ht (z : Fin 2 → ℂ) :
      (∑ i, ((Sum.elim (0 : Fin 90 → ℂ) z ∘ e.symm) i).re * f 0 i) =
        ∑ i, (z i).re * f 0 (right i) := by
    rw [split_sum]
    simp [hl, hr]
  rw [sample, pack, Finsupp.sum_add_index' (by simp) (by
    intro m a b
    simp [add_mul, Finset.sum_add_distrib]), Finsupp.sum_single_index (by simp),
    Finsupp.sum_mapRange_index (by simp)]
  change (spineCells 8 label v).sum (fun m z =>
    ∑ i, ((Sum.elim (-z) (0 : Fin 2 → ℂ) ∘ e.symm) i).re * f m i) +
    (∑ i, ((Sum.elim (0 : Fin 90 → ℂ) (ungauge fun j => ↑(x j)) ∘ e.symm) i).re * f 0 i) = _
  rw [ht, ← sample_spine, ports]
  simp only [hs, Finsupp.sum, Finset.sum_neg_distrib, add_comm, sub_eq_add_neg]
  have hd : ((x 0 : ℂ) / (gauge : ℂ)).re = x 0 / (gauge : ℝ) := by
    rw [← Complex.ofReal_ratCast, ← Complex.ofReal_div, Complex.ofReal_re]
  simp [Fin.sum_univ_two, ungauge, hd]

private def entry (m : ℤ) (i : Fin 92) (n : ℤ) (j : Fin 92) := K (m - n) i j

private lemma entry_symm (m : ℤ) (i : Fin 92) (n : ℤ) (j : Fin 92) :
    entry m i n j = entry n j m i := by
  rw [entry, K_symm, neg_sub, entry]

private lemma K_cast (l : ℤ) (i j : Fin 92) : lineKernel l i j = (K l i j : ℂ) := by
  unfold lineKernel K
  split_ifs <;> simp_all

private lemma sample_quad (x : Fin 2 → ℝ) (v : Test) :
    let u := pack label x v
    (toeplitzQuad lineKernel u).re = sample u (fun m i => sample u (entry m i)) := by
  intro u
  have hr (m : ℤ) (i : Fin 92) : u m i = ((u m i).re : ℂ) :=
    (Complex.conj_eq_iff_re.mp ((pack_source label x v).1 m i)).symm
  simp only [toeplitzQuad, dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum,
    Complex.re_sum, sample, Finsupp.sum, entry]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun n _ =>
    Finset.sum_congr rfl fun j _ => ?_
  rw [K_cast, hr m i, hr n j]
  simp [mul_comm]

private lemma port_entry (x : Fin 2 → ℝ) (m : ℤ) (i : Fin 90) :
    ports x (entry m (left i)) =
      (if (m,i) = (0,0) then x 0 + x 1 * ((gam : ℝ) / 2) else 0) +
      (if (m,i) = (0,1) then x 1 * ((eta : ℝ) / 4) else 0) +
      (if (m,i) = (1,1) then x 1 * ((eta : ℝ) / 4) else 0) +
      (if (m,i) = (0,2) then x 1 * ((eta : ℝ) / 4) else 0) +
      (if (m,i) = (0,24) then x 1 * ((eta : ℝ) / 4) else 0) := by
  have hg : (gauge : ℝ) ≠ 0 := by norm_num [OuterFiber.gauge]
  change x 0 / (gauge : ℝ) * K (m - 0) i 90 + x 1 * K (m - 0) i 91 = _
  rw [sub_zero]
  by_cases hm : m = 0
  · subst m
    simp only [K, ↓reduceIte, base, min_eq_left (by omega : i.val ≤ 90),
      max_eq_right (by omega : i.val ≤ 90), min_eq_left (by omega : i.val ≤ 91),
      max_eq_right (by omega : i.val ≤ 91), upper, Prod.mk.injEq, Fin.ext_iff,
      true_and, false_and, show (0 : ℤ) ≠ 1 by decide, show (90 : ℕ) ≠ 91 by decide]
    split_ifs <;> first | omega | (push_cast; field_simp; ring)
  · simp only [K, hm, ↓reduceIte, shift, Prod.mk.injEq, false_and, true_and, and_false, Fin.ext_iff,
      show (90 : ℕ) ≠ 91 by decide]
    split_ifs <;> first | omega | (push_cast; ring)

private lemma root_slot : label rootWord = (0,0) := rfl

private lemma neighbor_slots :
    label (leftMul 0 rootWord) = (0,1) ∧ label (leftMul 1 rootWord) = (1,1) ∧
    label (leftMul 2 rootWord) = (0,2) ∧ label (leftMul 3 rootWord) = (0,24) := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · change (0, branchSlot 0 2 (raySlot 2 (retainedVertex 2 0))) = _
    rw [raySlot_eq]
    rfl
  · change (0, branchSlot 0 3 (raySlot 3 (retainedVertex 3 0))) = _
    rw [raySlot_eq]
    rfl

private lemma root_kept : inSpineCells 8 rootWord := by
  intro i hi
  contradiction

private lemma neighbor_kept (c : Fin 4) : inSpineCells 8 (leftMul c rootWord) := by
  intro i hi
  fin_cases c
  · contradiction
  · contradiction
  · exact Or.inl rfl
  · exact Or.inl rfl

private lemma port_site (x : Fin 2 → ℝ) (w : FreeFourInv) (hw : inSpineCells 8 w) :
    ports x (entry (label w).1 (left (label w).2)) =
      (if w = rootWord then x 0 + x 1 * ((gam : ℝ) / 2) else 0) +
      ∑ c : Fin 4, if w = leftMul c rootWord then x 1 * ((eta : ℝ) / 4) else 0 := by
  have he (u : FreeFourInv) (hu : inSpineCells 8 u) : label w = label u ↔ w = u :=
    ⟨label_inj hw hu, congrArg label⟩
  obtain ⟨h₀, h₁, h₂, h₃⟩ := neighbor_slots
  rw [port_entry]
  simp only [Prod.mk.eta, ← root_slot, ← h₀, ← h₁, ← h₂, ← h₃,
    he _ root_kept, he _ (neighbor_kept _)]
  rw [show (∑ c : Fin 4, if w = leftMul c rootWord then x 1 * ((eta : ℝ) / 4) else 0) =
    _ from Fin.sum_univ_four _]
  simp only [add_assoc]

private lemma sites_ports (x : Fin 2 → ℝ) (v : Test) :
    sites v (fun m i => ports x (entry m i)) = pairing x v := by
  classical
  let s := v.support.filter (inSpineCells 8)
  have he (u : FreeFourInv) (hu : inSpineCells 8 u) (a : ℝ) :
      (∑ w ∈ s, v w * (if w = u then a else 0)) = v u * a := by
    by_cases hv : v u = 0 <;> simp [s, mul_ite, hu, Finsupp.mem_support_iff, hv]
  have ht (w : FreeFourInv) (hw : w ∈ s) :=
    congrArg (v w * ·) (port_site x w (Finset.mem_filter.mp hw).2)
  rw [sites, Finset.sum_congr (s₁ := s) rfl ht]
  simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib, he _ root_kept]
  rw [Finset.sum_comm]
  simp only [he _ (neighbor_kept _), pairing, ← Finset.sum_mul]
  ring

private lemma sites_sites (v : Test) :
    sites v (fun m i => sites v (entry m i)) = quad packedW v := by
  classical
  simp only [sites, entry, quad, packedW, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hu : inSpineCells 8 u
  · rw [ite_eq_left hu]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hw : inSpineCells 8 w <;> simp [hu, hw, left, mul_assoc]
  · simp [hu]

private lemma ports_sites (x : Fin 2 → ℝ) (v : Test) :
    ports x (fun m i => sites v (entry m i)) = pairing x v := by
  rw [← sites_ports]
  simp only [ports, sites, Finset.mul_sum, mul_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [entry_symm 0 (right 0), entry_symm 0 (right 1)]
  ring

private lemma ports_ports (x : Fin 2 → ℝ) :
    ports x (fun m i => ports x (entry m i)) = 0 := by
  have h (i j : Fin 2) : entry 0 (right i) 0 (right j) = 0 := by
    fin_cases i <;> fin_cases j <;> norm_num [entry, right, K, base, upper]
  simp only [ports, h, mul_zero, add_zero]

/-- Geometric packing for the two-source bordered Toeplitz operator. -/
theorem packing_identity : PackingIdentity label := by
  intro x v
  have ht (f g : ℤ → Fin 92 → ℝ) :
      ports x (fun m i => f m i - g m i) = ports x f - ports x g := by
    simp only [ports]
    ring
  have hs (f g : ℤ → Fin 92 → ℝ) :
      sites v (fun m i => f m i - g m i) = sites v f - sites v g := by
    simp only [sites, mul_sub, Finset.sum_sub_distrib]
  rw [sample_quad]
  simp only [sample_pack]
  rw [ht (fun m i => ports x (entry m i)) (fun m i => sites v (entry m i)),
    hs (fun m i => ports x (entry m i)) (fun m i => sites v (entry m i)),
    ports_ports, ports_sites, sites_ports, sites_sites, packed_quad]
  ring

end Packing

open OuterFiber

/-- The inner test for the concrete operators, for every probability space.
The choice of vertex law enters the outer test only. -/
theorem product_hinner (μ : Measure ℝ) [IsProbabilityMeasure μ] {bits : ℕ → ℕ}
    (checks : ∀ p ≤ 384, checkSchur p (bits p) = true) (v : Column 2 (H μ)) :
    let w := diagAct (P₁ μ) v
    ⟪sourceRow (D₁ μ) w, inverse μ (sourceRow (D₁ μ) w)⟫ ≤
      ⟪w, matrixLift integrated w⟫ :=
  hinner_of_checks checks Packing.packing_identity (product_inner μ) v

/-- Both auxiliary deterministic comparison model edges (`edge dilationLaw` and `edge semicircle`
for `model μ = D̃₀ + Z(v) D₁ + D₁ Z(v)`), conditional only on the finite 385-node Schur witness
checks. Applying these bounds to the manuscript's physical operator additionally requires the
conditional resolvent comparison `E_det[H_M(z)⁻¹] ⪯ A_*⁻¹`. -/
theorem model_edges {bits : ℕ → ℕ} (checks : ∀ p ≤ 384, checkSchur p (bits p) = true) :
    edge dilationLaw ≤ (z : ℝ) ∧ edge semicircle ≤ (z : ℝ) :=
  ⟨edge_le_of_packing _ checks Packing.packing_identity (.inl rfl),
    edge_le_of_packing _ checks Packing.packing_identity (.inr rfl)⟩

end Paley.Tree.Realization

end
