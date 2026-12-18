/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.FreeProb.CliqueDilationBridge
public import Paley.Quartet.SpectralTransferBridge
public import Paley.Tree.DilationAndSemiCert
public import Paley.Higher.Table1Assembly
import Mathlib.Tactic

/-!
# Concrete Boca-dilation shifted-moment and frame bridge

This module implements the concrete `lem:lift` (`eq:dilationmoment`) Boca-dilation trace-moment
transfer connecting `Paley.FreeProb.CliqueDilationBridge` (`stageBoca`, `stageBocaUCP`,
`stageCoordOp`, `stageBoca_coord_error_nat`, `stageBoca_trace_jensen`,
`stageBoca_trace_jensen_matrix`, `stageBoca_frame_moment_chain`) directly to:

* Weyl eigenvalue and Loewner trace-power monotonicity (`weyl_eigenvalue_count_mono_of_loewner_le`,
 `weyl_eigenvalue_mono_of_loewner_le`, `trace_pow_le_of_loewner_le`) and operator-norm
 perturbation trace-power comparison (`trace_pow_le_of_add_opNorm_le`,
 `tau_pow_le_ucp_of_norm_sub_le`, `matrix_ucp_shifted_trace_pow_le`),
* concrete `stageBoca` bilinear perturbation and shifted-moment transfer
 (`norm_sub_stageBocaUCP_lift_le`, `stageBoca_shifted_trace_pow_le`),
* the Row 7 (`0.66605`) end-to-end bound from `Higher.NontrivialMellinBound` and `stageBoca`
 dilated moments (`row7_bound_of_boca_single_stage`, `row7_bound_of_boca_dilated_moments`,
 `row7_bound_of_boca_dilated_moments_of_lt_forcing`), and
* the frame-state limsup transfer (`ucp2_matrix_frame_limsup_le`, `stageBoca_frame_limsup_le`,
 `stageBoca_bilinear_frame_limsup_le`) connecting into `Tree.Frame.state_norm_limsup_le` and
 `Tree.Frame.root_limsup_le`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.FreeProb.CliqueBocaFrameBridge

open Paley.FreeProb Paley.FreeProb.CliqueDilationBridge Paley.Tree Paley.Quartet
  ContinuousLinearMap Filter Matrix Topology
open scoped RealInnerProductSpace Matrix

/-! ## Weyl monotonicity and shifted-operator trace-power perturbation -/

section ShiftedTracePerturbation

private lemma ofLp_sum {ι α : Type*} (s : Finset α)
    (f : α → EuclideanSpace ℝ ι) :
    (⇑(∑ a ∈ s, f a) : ι → ℝ) = ∑ a ∈ s, ⇑(f a) := by
  classical
  induction s using Finset.induction with
  | empty =>
    ext i
    simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    ext i
    simp

private lemma mulVec_finset_sum {ι α : Type*} [Fintype ι] (A : Matrix ι ι ℝ)
    (s : Finset α) (f : α → ι → ℝ) :
    A *ᵥ (∑ a ∈ s, f a) = ∑ a ∈ s, A *ᵥ f a := by
  ext j
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

private lemma quad_eq_sum_eigenvalues {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (v : EuclideanSpace ℝ ι) :
    ⇑v ⬝ᵥ (A *ᵥ ⇑v) = ∑ i, hA.eigenvalues i * (hA.eigenvectorBasis.repr v i) ^ 2 := by
  let e := hA.eigenvectorBasis
  let c : ι → ℝ := fun i => e.repr v i
  have hv : v = ∑ i, c i • e i := (e.sum_repr v).symm
  have hAv : A *ᵥ ⇑v = ⇑(∑ i, (c i * hA.eigenvalues i) • e i) := by
    conv_lhs => rw [hv, ofLp_sum]
    rw [mulVec_finset_sum, ofLp_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsm : (⇑(c i • e i) : ι → ℝ) = c i • ⇑(e i) := by ext j; simp
    have hsm2 : (⇑((c i * hA.eigenvalues i) • e i) : ι → ℝ) =
        (c i * hA.eigenvalues i) • ⇑(e i) := by ext j; simp
    rw [hsm, hsm2, Matrix.mulVec_smul, hA.mulVec_eigenvectorBasis, smul_smul]
  have hdot : ⇑v ⬝ᵥ (A *ᵥ ⇑v) = ⟪v, ∑ i, (c i * hA.eigenvalues i) • e i⟫ := by
    rw [hAv, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  rw [hdot, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_right, real_inner_comm]
  have hrepr : ⟪e i, v⟫ = c i := (e.repr_apply_apply v i).symm
  rw [hrepr]
  ring

private lemma dot_self_eq_sum_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (v : EuclideanSpace ℝ ι) :
    ⇑v ⬝ᵥ ⇑v = ∑ i, (hA.eigenvectorBasis.repr v i) ^ 2 := by
  let e := hA.eigenvectorBasis
  have hv : ⇑v ⬝ᵥ ⇑v = ⟪v, ∑ i, (e.repr v i) • e i⟫ := by
    rw [e.sum_repr v, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [hv, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_right, real_inner_comm, ← e.repr_apply_apply v i, sq]

private lemma posSemidef_quad_nonneg {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (v : EuclideanSpace ℝ ι) :
    0 ≤ ⇑v ⬝ᵥ (A *ᵥ ⇑v) := by
  classical
  rw [quad_eq_sum_eigenvalues hA.isHermitian v]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hA.eigenvalues_nonneg i) (sq_nonneg _)

private lemma repr_eq_zero_of_mem_span {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (p : ι → Prop)
    {v : EuclideanSpace ℝ ι}
    (hv : v ∈ Submodule.span ℝ (Set.range fun j : {j // p j} => hA.eigenvectorBasis j.val))
    {i : ι} (hi : ¬ p i) :
    hA.eigenvectorBasis.repr v i = 0 := by
  have hle : Submodule.span ℝ (Set.range fun j : {j // p j} => hA.eigenvectorBasis j.val) ≤
      (innerSL ℝ (hA.eigenvectorBasis i)).ker := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    change ⟪hA.eigenvectorBasis i, hA.eigenvectorBasis j.val⟫ = 0
    exact hA.eigenvectorBasis.orthonormal.2 (fun he => hi (he ▸ j.property))
  rw [OrthonormalBasis.repr_apply_apply]
  exact hle hv

/-- Weyl eigenvalue-count monotonicity: if `P ⪯ Q` in Loewner order, then for every threshold
`t : ℝ`, `Q` has at least as many eigenvalues `≥ t` as `P`. -/
theorem weyl_eigenvalue_count_mono_of_loewner_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P Q : Matrix ι ι ℝ} (hP : P.IsHermitian) (hQ : Q.IsHermitian)
    (hQP : (Q - P).PosSemidef) (t : ℝ) :
    (Finset.univ.filter fun i => t ≤ hP.eigenvalues i).card ≤
      (Finset.univ.filter fun i => t ≤ hQ.eigenvalues i).card := by
  let S := {i : ι // t ≤ hP.eigenvalues i}
  let T := {i : ι // hQ.eigenvalues i < t}
  let V := Submodule.span ℝ (Set.range fun i : S => hP.eigenvectorBasis i.val)
  let W := Submodule.span ℝ (Set.range fun i : T => hQ.eigenvectorBasis i.val)
  have hdisj : V ⊓ W = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    rw [Submodule.mem_bot]
    by_contra hv0
    have hP_ge : t * (⇑v ⬝ᵥ ⇑v) ≤ ⇑v ⬝ᵥ (P *ᵥ ⇑v) := by
      rw [dot_self_eq_sum_sq hP v, quad_eq_sum_eigenvalues hP v, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hi : t ≤ hP.eigenvalues i
      · exact mul_le_mul_of_nonneg_right hi (sq_nonneg _)
      · have h0 := repr_eq_zero_of_mem_span hP (fun j => t ≤ hP.eigenvalues j) hv.1 hi
        simp [h0]
    have hQ_lt : ⇑v ⬝ᵥ (Q *ᵥ ⇑v) < t * (⇑v ⬝ᵥ ⇑v) := by
      rw [dot_self_eq_sum_sq hQ v, quad_eq_sum_eigenvalues hQ v, Finset.mul_sum]
      have hpos : 0 < ∑ i, (hQ.eigenvectorBasis.repr v i) ^ 2 := by
        rw [← dot_self_eq_sum_sq hQ v]
        have hdot : ⇑v ⬝ᵥ ⇑v = ‖v‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
        rw [hdot]
        exact sq_pos_of_pos (norm_pos_iff.mpr hv0)
      have hex : ∃ i₀ ∈ (Finset.univ : Finset ι),
          hQ.eigenvalues i₀ * (hQ.eigenvectorBasis.repr v i₀) ^ 2 <
            t * (hQ.eigenvectorBasis.repr v i₀) ^ 2 := by
        by_contra hall
        have hall' : ∀ i : ι, hQ.eigenvectorBasis.repr v i = 0 := by
          intro i
          by_cases hi : hQ.eigenvalues i < t
          · by_contra hne
            exact hall ⟨i, Finset.mem_univ i,
              mul_lt_mul_of_pos_right hi (sq_pos_of_ne_zero hne)⟩
          · exact repr_eq_zero_of_mem_span hQ (fun j => hQ.eigenvalues j < t) hv.2 hi
        have hsum0 : ∑ i : ι, (hQ.eigenvectorBasis.repr v i) ^ 2 = 0 :=
          Finset.sum_eq_zero fun i _ => by simp [hall' i]
        linarith
      refine Finset.sum_lt_sum (fun i _ => ?_) hex
      by_cases hi : hQ.eigenvalues i < t
      · exact mul_le_mul_of_nonneg_right hi.le (sq_nonneg _)
      · have h0 := repr_eq_zero_of_mem_span hQ (fun j => hQ.eigenvalues j < t) hv.2 hi
        simp [h0]
    have hQP_nn := posSemidef_quad_nonneg hQP v
    rw [sub_mulVec, dotProduct_sub, sub_nonneg] at hQP_nn
    linarith
  have hfinV : Module.finrank ℝ V = Fintype.card S :=
    finrank_span_eq_card (hP.eigenvectorBasis.orthonormal.linearIndependent.comp
      (Subtype.val : S → ι) Subtype.val_injective)
  have hfinW : Module.finrank ℝ W = Fintype.card T :=
    finrank_span_eq_card (hQ.eigenvectorBasis.orthonormal.linearIndependent.comp
      (Subtype.val : T → ι) Subtype.val_injective)
  have htop : V ⊔ W ≤ Submodule.span ℝ (Set.range hQ.eigenvectorBasis) := by
    intro v _
    rw [← hQ.eigenvectorBasis.sum_repr v]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hfinSup : Module.finrank ℝ ↥(V ⊔ W) ≤ Fintype.card ι :=
    (Submodule.finrank_mono htop).trans_eq
      (finrank_span_eq_card hQ.eigenvectorBasis.orthonormal.linearIndependent)
  have hsum_le : Fintype.card S + Fintype.card T ≤ Fintype.card ι := by
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq V W
    rw [hdisj, finrank_bot, add_zero, hfinV, hfinW] at hadd
    omega
  have hcardS : Fintype.card S = (Finset.univ.filter fun i => t ≤ hP.eigenvalues i).card :=
    Fintype.card_subtype _
  have hcardT : Fintype.card T = (Finset.univ.filter fun i => hQ.eigenvalues i < t).card :=
    Fintype.card_subtype _
  have hpart : (Finset.univ.filter fun i => t ≤ hQ.eigenvalues i).card +
      (Finset.univ.filter fun i => hQ.eigenvalues i < t).card = Fintype.card ι := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι))
      (p := fun i => t ≤ hQ.eigenvalues i)
    simp only [Finset.card_univ, not_le] at h
    exact h
  omega

/-- Weyl sorted-eigenvalue monotonicity: if `P ⪯ Q` and `σ, τ` sort the eigenvalues of `P` and
`Q` in nondecreasing order, then `λ_{σ(k)}(P) ≤ λ_{τ(k)}(Q)` for every `k : Fin d`. -/
theorem weyl_eigenvalue_mono_of_loewner_le {d : ℕ} {P Q : Matrix (Fin d) (Fin d) ℝ}
    (hP : P.IsHermitian) (hQ : Q.IsHermitian) (hQP : (Q - P).PosSemidef)
    (σ τ : Equiv.Perm (Fin d))
    (hσ : Monotone (hP.eigenvalues ∘ σ)) (hτ : Monotone (hQ.eigenvalues ∘ τ))
    (k : Fin d) :
    hP.eigenvalues (σ k) ≤ hQ.eigenvalues (τ k) := by
  by_contra hlt
  have hlt' : hQ.eigenvalues (τ k) < hP.eigenvalues (σ k) := lt_of_not_ge hlt
  let t := hP.eigenvalues (σ k)
  have hcount := weyl_eigenvalue_count_mono_of_loewner_le hP hQ hQP t
  have hP_eq : (Finset.univ.filter fun i => t ≤ hP.eigenvalues i).card =
      (Finset.univ.filter fun j => t ≤ hP.eigenvalues (σ j)).card := by
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    exact Fintype.card_congr (Equiv.subtypeEquiv σ.symm fun i => by simp)
  have hQ_eq : (Finset.univ.filter fun i => t ≤ hQ.eigenvalues i).card =
      (Finset.univ.filter fun j => t ≤ hQ.eigenvalues (τ j)).card := by
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    exact Fintype.card_congr (Equiv.subtypeEquiv τ.symm fun i => by simp)
  have hP_ge : (Finset.univ.filter fun j : Fin d => k ≤ j).card ≤
      (Finset.univ.filter fun j : Fin d => t ≤ hP.eigenvalues (σ j)).card := by
    refine Finset.card_le_card fun j hj => ?_
    rw [Finset.mem_filter] at hj ⊢
    exact ⟨Finset.mem_univ j, hσ hj.2⟩
  have hQ_le : (Finset.univ.filter fun j : Fin d => t ≤ hQ.eigenvalues (τ j)).card ≤
      (Finset.univ.filter fun j : Fin d => k < j).card := by
    refine Finset.card_le_card fun j hj => ?_
    rw [Finset.mem_filter] at hj ⊢
    refine ⟨Finset.mem_univ j, ?_⟩
    by_contra hjk
    have hle : hQ.eigenvalues (τ j) ≤ hQ.eigenvalues (τ k) := hτ (le_of_not_gt hjk)
    linarith [hj.2]
  have hstrict : (Finset.univ.filter fun j : Fin d => k < j).card <
      (Finset.univ.filter fun j : Fin d => k ≤ j).card := by
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun j hj => ?_, fun heq => ?_⟩
    · rw [Finset.mem_filter] at hj ⊢
      exact ⟨Finset.mem_univ j, hj.2.le⟩
    · have hk : k ∈ Finset.univ.filter fun j : Fin d => k ≤ j := by simp
      rw [← heq, Finset.mem_filter] at hk
      exact lt_irrefl k hk.2
  omega

private lemma card_filter_succAbove {n : ℕ} (p : Fin (n + 1) → Prop) [DecidablePred p]
    (i₀ : Fin (n + 1)) :
    (Finset.univ.filter p).card =
      (Finset.univ.filter fun k : Fin n => p (i₀.succAbove k)).card +
        if p i₀ then 1 else 0 := by
  have h1 : (Finset.univ.filter p).card = ∑ i : Fin (n + 1), if p i then 1 else 0 := by
    rw [Finset.card_filter]
  have h2 : (Finset.univ.filter fun k : Fin n => p (i₀.succAbove k)).card =
      ∑ k : Fin n, if p (i₀.succAbove k) then 1 else 0 := by
    rw [Finset.card_filter]
  rw [h1, h2, Fin.sum_univ_succAbove _ i₀, add_comm]

private lemma sum_mono_of_card_le {n : ℕ} {a b : Fin n → ℝ}
    (hcount : ∀ t : ℝ, (Finset.univ.filter fun i => t ≤ a i).card ≤
      (Finset.univ.filter fun i => t ≤ b i).card)
    {f : ℝ → ℝ} (hf : Monotone f) :
    ∑ i, f (a i) ≤ ∑ i, f (b i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ a Finset.univ_nonempty
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_max_image Finset.univ b Finset.univ_nonempty
    have hmax : a i₀ ≤ b j₀ := by
      have hpos : 0 < (Finset.univ.filter fun j => a i₀ ≤ b j).card := by
        have hi0_mem : i₀ ∈ Finset.univ.filter fun i => a i₀ ≤ a i := by simp
        exact (Finset.card_pos.mpr ⟨i₀, hi0_mem⟩).trans_le (hcount (a i₀))
      obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
      exact (Finset.mem_filter.mp hj).2.trans (hj₀ j (Finset.mem_univ j))
    have hsub : ∀ t : ℝ,
        (Finset.univ.filter fun k : Fin n => t ≤ a (i₀.succAbove k)).card ≤
          (Finset.univ.filter fun k : Fin n => t ≤ b (j₀.succAbove k)).card := by
      intro t
      by_cases ht : t ≤ a i₀
      · have ht' : t ≤ b j₀ := ht.trans hmax
        have ha := card_filter_succAbove (fun i => t ≤ a i) i₀
        have hb := card_filter_succAbove (fun j => t ≤ b j) j₀
        have hc := hcount t
        simp only [ht, ↓reduceIte] at ha
        simp only [ht', ↓reduceIte] at hb
        omega
      · have hzero : (Finset.univ.filter fun k : Fin n => t ≤ a (i₀.succAbove k)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro k _
          have hk := hi₀ (i₀.succAbove k) (Finset.mem_univ _)
          linarith
        omega
    rw [Fin.sum_univ_succAbove _ i₀, Fin.sum_univ_succAbove _ j₀]
    exact add_le_add (hf hmax) (ih hsub)

/-- Loewner trace-power monotonicity: if `0 ⪯ P ⪯ Q` for real symmetric matrices, then
`(P ^ k).trace ≤ (Q ^ k).trace` for every `k : ℕ`. -/
theorem trace_pow_le_of_loewner_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P Q : Matrix ι ι ℝ} (hP : P.PosSemidef) (hQP : (Q - P).PosSemidef) (k : ℕ) :
    (P ^ k).trace ≤ (Q ^ k).trace := by
  have hQ_herm : Q.IsHermitian := by
    rw [Matrix.IsHermitian, ← add_sub_cancel P Q, Matrix.conjTranspose_add,
      hP.isHermitian.eq, hQP.isHermitian.eq]
  have hQ_nonneg : ∀ i : ι, 0 ≤ hQ_herm.eigenvalues i := by
    have h0 := weyl_eigenvalue_count_mono_of_loewner_le hP.isHermitian hQ_herm hQP 0
    have hP0 : (Finset.univ.filter fun i : ι => (0 : ℝ) ≤ hP.isHermitian.eigenvalues i).card =
        Fintype.card ι := by
      rw [Finset.filter_true_of_mem fun i _ => hP.eigenvalues_nonneg i, Finset.card_univ]
    have hQ0 :
        (Finset.univ.filter fun i : ι => (0 : ℝ) ≤ hQ_herm.eigenvalues i) = Finset.univ := by
      refine Finset.eq_univ_of_card _ ?_
      have hle : (Finset.univ.filter fun i : ι => (0 : ℝ) ≤ hQ_herm.eigenvalues i).card ≤
          Fintype.card ι :=
        (Finset.card_le_card (Finset.subset_univ _)).trans_eq Finset.card_univ
      omega
    intro i
    have hi : i ∈ Finset.univ.filter fun j : ι => (0 : ℝ) ≤ hQ_herm.eigenvalues j := by
      rw [hQ0]
      exact Finset.mem_univ i
    exact (Finset.mem_filter.mp hi).2
  rw [trace_pow_eq_sum_eigenvalues hP.isHermitian k, trace_pow_eq_sum_eigenvalues hQ_herm k]
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let a : Fin (Fintype.card ι) → ℝ := hP.isHermitian.eigenvalues ∘ e.symm
  let b : Fin (Fintype.card ι) → ℝ := hQ_herm.eigenvalues ∘ e.symm
  let f : ℝ → ℝ := fun x => (max x 0) ^ k
  have hf : Monotone f := fun x y hxy =>
    pow_le_pow_left₀ (le_max_right _ _) (max_le_max_right 0 hxy) k
  have hcount : ∀ t : ℝ, (Finset.univ.filter fun i => t ≤ a i).card ≤
      (Finset.univ.filter fun i => t ≤ b i).card := by
    intro t
    have ha : (Finset.univ.filter fun i => t ≤ a i).card =
        (Finset.univ.filter fun i => t ≤ hP.isHermitian.eigenvalues i).card := by
      rw [← Fintype.card_subtype, ← Fintype.card_subtype]
      exact Fintype.card_congr (Equiv.subtypeEquiv e.symm fun _ => Iff.rfl)
    have hb : (Finset.univ.filter fun i => t ≤ b i).card =
        (Finset.univ.filter fun i => t ≤ hQ_herm.eigenvalues i).card := by
      rw [← Fintype.card_subtype, ← Fintype.card_subtype]
      exact Fintype.card_congr (Equiv.subtypeEquiv e.symm fun _ => Iff.rfl)
    rw [ha, hb]
    exact weyl_eigenvalue_count_mono_of_loewner_le hP.isHermitian hQ_herm hQP t
  have hsum := sum_mono_of_card_le hcount hf
  have hsum_a : ∑ i : Fin (Fintype.card ι), f (a i) =
      ∑ i : ι, hP.isHermitian.eigenvalues i ^ k := by
    have h1 : ∀ i : Fin (Fintype.card ι),
        f (a i) = (hP.isHermitian.eigenvalues (e.symm i)) ^ k := fun i => by
      simp [f, a, max_eq_left (hP.eigenvalues_nonneg (e.symm i))]
    simp_rw [h1]
    exact Equiv.sum_comp e.symm (fun i => hP.isHermitian.eigenvalues i ^ k)
  have hsum_b : ∑ i : Fin (Fintype.card ι), f (b i) = ∑ i : ι, hQ_herm.eigenvalues i ^ k := by
    have h1 : ∀ i : Fin (Fintype.card ι), f (b i) = (hQ_herm.eigenvalues (e.symm i)) ^ k :=
      fun i => by simp [f, b, max_eq_left (hQ_nonneg (e.symm i))]
    simp_rw [h1]
    exact Equiv.sum_comp e.symm (fun i => hQ_herm.eigenvalues i ^ k)
  linarith

/-- Operator-norm proximity `‖X - Y‖ ≤ ε` implies `X ⪯ Y + ε • 1` as quadratic forms. -/
theorem posOp_add_smul_sub_of_norm_sub_le {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℝ K] {X Y : K →L[ℝ] K} {ε : ℝ} (hε : ‖X - Y‖ ≤ ε) :
    PosOp ((Y + ε • (1 : K →L[ℝ] K)) - X) := by
  intro x
  have h1 : ⟪x, (X - Y) x⟫ ≤ ‖X - Y‖ * ⟪x, x⟫ := by
    calc ⟪x, (X - Y) x⟫
        ≤ ‖x‖ * ‖(X - Y) x‖ := real_inner_le_norm x ((X - Y) x)
      _ ≤ ‖x‖ * (‖X - Y‖ * ‖x‖) :=
          mul_le_mul_of_nonneg_left ((X - Y).le_opNorm x) (norm_nonneg x)
      _ = ‖X - Y‖ * ‖x‖ ^ 2 := by ring
      _ = ‖X - Y‖ * ⟪x, x⟫ := by rw [real_inner_self_eq_norm_sq]
  have h2 : ⟪x, (X - Y) x⟫ ≤ ε * ⟪x, x⟫ :=
    h1.trans (mul_le_mul_of_nonneg_right hε real_inner_self_nonneg)
  have h3 : ((Y + ε • (1 : K →L[ℝ] K)) - X) x = ε • x - (X - Y) x := by
    simp only [sub_apply, add_apply, smul_apply, one_apply_eq_self]
    abel
  rw [h3, inner_sub_right, real_inner_smul_right, sub_nonneg]
  exact h2

/-- Self-adjoint operator-norm proximity `‖X - Y‖ ≤ ε` gives `((Y + ε • 1) - X).IsPositive`. -/
theorem isPositive_add_smul_sub_of_norm_sub_le {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℝ K] [CompleteSpace K] {X Y : K →L[ℝ] K}
    (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y) {ε : ℝ} (hε : ‖X - Y‖ ≤ ε) :
    ((Y + ε • (1 : K →L[ℝ] K)) - X).IsPositive := by
  refine (isPositive_iff' _).mpr ⟨?_, fun x => ?_⟩
  · exact (hY.add ((IsSelfAdjoint.all ε).smul (IsSelfAdjoint.one _))).sub hX
  · rw [real_inner_comm]
    exact posOp_add_smul_sub_of_norm_sub_le hε x

/-- Shifting a self-adjoint operator by `M ≥ ‖T‖` yields a positive operator. -/
theorem isPositive_smul_one_add_of_norm_le {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℝ K] [CompleteSpace K] {T : K →L[ℝ] K}
    (hT : IsSelfAdjoint T) {M : ℝ} (hM : ‖T‖ ≤ M) :
    (M • (1 : K →L[ℝ] K) + T).IsPositive := by
  have hneg : IsSelfAdjoint (-T) := by
    rw [IsSelfAdjoint, star_neg, hT.star_eq]
  have h := isPositive_add_smul_sub_of_norm_sub_le (Y := (0 : K →L[ℝ] K)) hneg
    (by simp [IsSelfAdjoint]) (ε := M) (by simpa using hM)
  convert h using 1
  abel

/-- Trace-power comparison under an operator-norm perturbation: if `X` is positive, `Y` is
self-adjoint, and `‖X - Y‖ ≤ ε`, then `tr(X^k) ≤ tr((Y + ε • 1)^k)` for every `k : ℕ`. -/
theorem trace_pow_le_of_add_opNorm_le {d : ℕ}
    {X Y : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hXpos : X.IsPositive) (hY : IsSelfAdjoint Y) {ε : ℝ} (hε : ‖X - Y‖ ≤ ε) (k : ℕ) :
    ((coords d X) ^ k).trace ≤ ((coords d Y + ε • (1 : Frame.Mat d)) ^ k).trace := by
  have hP : (coords d X).PosSemidef := (coords_positive X).mpr hXpos
  have hQP : ((coords d Y + ε • (1 : Frame.Mat d)) - coords d X).PosSemidef := by
    have hpos := isPositive_add_smul_sub_of_norm_sub_le hXpos.isSelfAdjoint hY hε
    have heq : coords d ((Y + ε • (1 : EuclideanSpace ℝ (Fin d) →L[ℝ]
          EuclideanSpace ℝ (Fin d))) - X) =
        (coords d Y + ε • (1 : Frame.Mat d)) - coords d X := by
      rw [map_sub, map_add, map_smul, map_one]
    rw [← heq]
    exact (coords_positive _).mpr hpos
  exact trace_pow_le_of_loewner_le hP hQP k

/-- Shifted trace-power transfer through a UCP2 map `Φ` with operator-norm error `‖X - Φ T‖ ≤ ε`:
combining `trace_pow_le_of_add_opNorm_le` with `trace_jensen_shift`. -/
theorem tau_pow_le_ucp_of_norm_sub_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {d : ℕ}
    (Φ : UCP2 H (EuclideanSpace ℝ (Fin d)))
    {X : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {T : H →L[ℝ] H} {M ε : ℝ}
    (hT : IsSelfAdjoint T) (hε : ‖X - Φ T‖ ≤ ε)
    (hXpos : (M • (1 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) + X).IsPositive)
    (hTpos : ((M + ε) • (1 : H →L[ℝ] H) + T).IsPositive) (k : ℕ) :
    Frame.τ ((M • (1 : Frame.Mat d) + coords d X) ^ k) ≤
      Frame.τ (Φ.matrix (((M + ε) • (1 : H →L[ℝ] H) + T) ^ k)) := by
  let X' : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) := M • 1 + X
  let Y' : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) := M • 1 + Φ T
  have hY' : IsSelfAdjoint Y' :=
    ((IsSelfAdjoint.all M).smul (IsSelfAdjoint.one _)).add (Φ.map_selfAdjoint hT)
  have hdiff : X' - Y' = X - Φ T := by
    dsimp only [X', Y']
    abel
  have htr := trace_pow_le_of_add_opNorm_le hXpos hY' (ε := ε) (by rw [hdiff]; exact hε) k
  have hX'_mat : coords d X' = M • (1 : Frame.Mat d) + coords d X := by
    dsimp only [X']
    rw [map_add, map_smul, map_one]
  have hY'_mat : coords d Y' + ε • (1 : Frame.Mat d) =
      (M + ε) • (1 : Frame.Mat d) + Φ.matrix T := by
    change coords d (M • 1 + Φ T) + ε • (1 : Frame.Mat d) = _
    rw [map_add, map_smul, map_one, add_smul]
    change M • 1 + Φ.matrix T + ε • 1 = M • 1 + ε • 1 + Φ.matrix T
    abel
  rw [hX'_mat, hY'_mat] at htr
  have hstep1 : Frame.τ ((M • (1 : Frame.Mat d) + coords d X) ^ k) ≤
      Frame.τ (((M + ε) • (1 : Frame.Mat d) + Φ.matrix T) ^ k) :=
    div_le_div_of_nonneg_right htr (Nat.cast_nonneg d)
  exact hstep1.trans (trace_jensen_shift Φ hTpos k)

/-- Matrix-input shifted trace-power transfer through a finite-dimensional UCP2 compression,
combining `trace_pow_le_of_add_opNorm_le` with `stageBoca_trace_jensen_matrix`. -/
theorem matrix_ucp_shifted_trace_pow_le {n d : ℕ}
    (Ψ : UCP2 (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin d)))
    {X : Frame.Mat d} {T : Frame.Mat n} {M ε : ℝ}
    (hT : T.IsHermitian)
    (hε : ‖(coords d).symm X - Ψ ((coords n).symm T)‖ ≤ ε)
    (hXpos : (M • (1 : Frame.Mat d) + X).PosSemidef)
    (hTpos : ((M + ε) • (1 : Frame.Mat n) + T).PosSemidef) (k : ℕ) :
    Frame.τ ((M • (1 : Frame.Mat d) + X) ^ k) ≤
      Frame.τ (Ψ.matrix ((coords n).symm (((M + ε) • (1 : Frame.Mat n) + T) ^ k))) := by
  have hTsa : IsSelfAdjoint ((coords n).symm T) := (isHermitian_iff_isSelfAdjoint.mp hT).map _
  have hXpos' : (M • (1 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) +
      (coords d).symm X).IsPositive := by
    have h1 := (coords_positive ((coords d).symm (M • (1 : Frame.Mat d) + X))).mp
      (by rw [StarAlgEquiv.apply_symm_apply]; exact hXpos)
    simpa only [map_add, map_smul, map_one] using h1
  have hY'sa : IsSelfAdjoint (M • (1 : EuclideanSpace ℝ (Fin d) →L[ℝ]
      EuclideanSpace ℝ (Fin d)) + Ψ ((coords n).symm T)) :=
    ((IsSelfAdjoint.all M).smul (IsSelfAdjoint.one _)).add (Ψ.map_selfAdjoint hTsa)
  have hdiff : (M • (1 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) +
        (coords d).symm X) -
      (M • (1 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) +
        Ψ ((coords n).symm T)) =
      (coords d).symm X - Ψ ((coords n).symm T) := by abel
  have htr := trace_pow_le_of_add_opNorm_le hXpos' hY'sa (ε := ε) (by rw [hdiff]; exact hε) k
  have h1 : coords d (M • (1 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) +
      (coords d).symm X) = M • (1 : Frame.Mat d) + X := by
    rw [map_add, map_smul, map_one, StarAlgEquiv.apply_symm_apply]
  have h2 : coords d (M • (1 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) +
      Ψ ((coords n).symm T)) + ε • (1 : Frame.Mat d) =
      (M + ε) • (1 : Frame.Mat d) + Ψ.matrix ((coords n).symm T) := by
    rw [map_add, map_smul, map_one, add_smul]
    change M • 1 + Ψ.matrix ((coords n).symm T) + ε • 1 =
      M • 1 + ε • 1 + Ψ.matrix ((coords n).symm T)
    abel
  rw [h1, h2] at htr
  have hstep1 : Frame.τ ((M • (1 : Frame.Mat d) + X) ^ k) ≤
      Frame.τ (((M + ε) • (1 : Frame.Mat d) + Ψ.matrix ((coords n).symm T)) ^ k) :=
    div_le_div_of_nonneg_right htr (Nat.cast_nonneg d)
  exact hstep1.trans (stageBoca_trace_jensen_matrix Ψ hTpos k)

end ShiftedTracePerturbation

/-! ## Concrete `stageBoca` shifted-moment transfer (`lem:lift` / `eq:dilationmoment`) -/

section StageBocaLift

/-- Bilinear forcing operator
`π a + ((1 / Degree8.scale) • B) * π b + π b * ((1 / Degree8.scale) • B)`. -/
def bilinearOp {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A]
    (π : A →⋆ₐ[ℝ] (K →L[ℝ] K)) (B : K →L[ℝ] K) (a b : A) : K →L[ℝ] K :=
  π a + ((1 / Degree8.scale) • B) * π b + π b * ((1 / Degree8.scale) • B)

/-- Stage-`m` Boca-dilated bilinear operator
`stageBocaRight a + stageCoordOp * stageBocaRight b + stageBocaRight b * stageCoordOp`. -/
def stageBocaBilinearOp {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    [CompleteSpace K] [FiniteDimensional ℝ K]
    {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A]
    {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]
    (m : ℕ) {B : K →L[ℝ] K} (hv : IsSelfAdjoint B) (hB : ‖B‖ ≤ 2)
    (π : A →⋆ₐ[ℝ] (K →L[ℝ] K)) (ρ : A →⋆ₐ[ℝ] (D →L[ℝ] D)) (v : D) (hv_norm : ‖v‖ = 1)
    (a b : A) :
    stageBocaH m K ρ v hv_norm →L[ℝ] stageBocaH m K ρ v hv_norm :=
  stageBocaRight m π ρ v hv_norm a +
    stageCoordOp m hv hB ρ v hv_norm * stageBocaRight m π ρ v hv_norm b +
    stageBocaRight m π ρ v hv_norm b * stageCoordOp m hv hB ρ v hv_norm

private lemma isSelfAdjoint_mul_add_mul {R : Type*} [Ring R] [StarRing R] {u v : R}
    (hu : IsSelfAdjoint u) (hv : IsSelfAdjoint v) : IsSelfAdjoint (u * v + v * u) := by
  rw [IsSelfAdjoint, star_add, star_mul, star_mul, hu.star_eq, hv.star_eq, add_comm]

theorem bilinearOp_isSelfAdjoint {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    [CompleteSpace K] {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A]
    (π : A →⋆ₐ[ℝ] (K →L[ℝ] K)) {B : K →L[ℝ] K} (hv : IsSelfAdjoint B)
    {a b : A} (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b) :
    IsSelfAdjoint (bilinearOp π B a b) := by
  unfold bilinearOp
  rw [add_assoc]
  exact (ha.map π).add (isSelfAdjoint_mul_add_mul ((IsSelfAdjoint.all _).smul hv) (hb.map π))

theorem stageCoordOp_isSelfAdjoint {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    [CompleteSpace K] [FiniteDimensional ℝ K]
    {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A]
    {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]
    (m : ℕ) {B : K →L[ℝ] K} (hv : IsSelfAdjoint B) (hB : ‖B‖ ≤ 2)
    (ρ : A →⋆ₐ[ℝ] (D →L[ℝ] D)) (v : D) (hv_norm : ‖v‖ = 1) :
    IsSelfAdjoint (stageCoordOp m hv hB ρ v hv_norm) := by
  unfold stageCoordOp
  rw [IsSelfAdjoint, ← map_star]
  rfl

theorem stageBocaBilinearOp_isSelfAdjoint {K : Type} [NormedAddCommGroup K]
    [InnerProductSpace ℝ K] [CompleteSpace K] [FiniteDimensional ℝ K]
    {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A]
    {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]
    (m : ℕ) {B : K →L[ℝ] K} (hv : IsSelfAdjoint B) (hB : ‖B‖ ≤ 2)
    (π : A →⋆ₐ[ℝ] (K →L[ℝ] K)) (ρ : A →⋆ₐ[ℝ] (D →L[ℝ] D)) (v : D) (hv_norm : ‖v‖ = 1)
    {a b : A} (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b) :
    IsSelfAdjoint (stageBocaBilinearOp m hv hB π ρ v hv_norm a b) := by
  unfold stageBocaBilinearOp
  rw [add_assoc]
  exact (ha.map _).add
    (isSelfAdjoint_mul_add_mul (stageCoordOp_isSelfAdjoint m hv hB ρ v hv_norm) (hb.map _))

/-- Exact `O(1 / (m + 1))` operator-norm error comparing `bilinearOp π B a b` against the
`stageBocaUCP` compression of `stageBocaBilinearOp`. -/
theorem norm_sub_stageBocaUCP_lift_le {K : Type} [NormedAddCommGroup K]
    [InnerProductSpace ℝ K] [CompleteSpace K] [FiniteDimensional ℝ K]
    {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A]
    {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]
    (m : ℕ) {B : K →L[ℝ] K} (hv : IsSelfAdjoint B) (hB : ‖B‖ ≤ 2)
    (π : A →⋆ₐ[ℝ] (K →L[ℝ] K)) (ρ : A →⋆ₐ[ℝ] (D →L[ℝ] D)) (v : D) (hv_norm : ‖v‖ = 1)
    (a b : A) :
    ‖bilinearOp π B a b -
        stageBocaUCP m π ρ v hv_norm (stageBocaBilinearOp m hv hB π ρ v hv_norm a b)‖ ≤
      2 * ‖π b‖ * (6 / ((m + 1 : ℝ) * Degree8.scale)) := by
  let S := stageBocaUCP m π ρ v hv_norm (stageCoordOp m hv hB ρ v hv_norm)
  let T := (1 / Degree8.scale) • B
  have hlift : stageBocaUCP m π ρ v hv_norm (stageBocaBilinearOp m hv hB π ρ v hv_norm a b) =
      π a + S * π b + π b * S := by
    dsimp only [stageBocaBilinearOp, stageCoordOp, S]
    rw [stageBoca_lift, ← stageBoca_compress₁ m hv hB π ρ v hv_norm (stageCoord m)]
  have hsub : bilinearOp π B a b -
        stageBocaUCP m π ρ v hv_norm (stageBocaBilinearOp m hv hB π ρ v hv_norm a b) =
      (T - S) * π b + π b * (T - S) := by
    rw [hlift, bilinearOp, sub_mul, mul_sub]
    abel
  rw [hsub]
  have herr : ‖T - S‖ ≤ 6 / ((m + 1 : ℝ) * Degree8.scale) := by
    rw [norm_sub_rev]
    exact stageBoca_coord_error_nat m hv hB π ρ v hv_norm
  calc ‖(T - S) * π b + π b * (T - S)‖
      ≤ ‖(T - S) * π b‖ + ‖π b * (T - S)‖ := norm_add_le _ _
    _ ≤ ‖T - S‖ * ‖π b‖ + ‖π b‖ * ‖T - S‖ :=
        add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = 2 * ‖π b‖ * ‖T - S‖ := by ring
    _ ≤ 2 * ‖π b‖ * (6 / ((m + 1 : ℝ) * Degree8.scale)) :=
        mul_le_mul_of_nonneg_left herr (by positivity)

/-- Concrete `lem:lift` (`eq:dilationmoment`) shifted trace-power transfer for `stageBoca` with an
arbitrary uniform error upper bound `ε ≥ 2 * ‖π b‖ * (6 / ((m + 1) * Degree8.scale))`. -/
theorem stageBoca_shifted_trace_pow_le_of_le {d : ℕ}
    {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A]
    {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]
    (m : ℕ) {B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hv : IsSelfAdjoint B) (hB : ‖B‖ ≤ 2)
    (π : A →⋆ₐ[ℝ] (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (ρ : A →⋆ₐ[ℝ] (D →L[ℝ] D)) (v : D) (hv_norm : ‖v‖ = 1)
    {a b : A} (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b)
    {M ε : ℝ} (hε : 2 * ‖π b‖ * (6 / ((m + 1 : ℝ) * Degree8.scale)) ≤ ε)
    (hYpos : (M • (1 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) +
      bilinearOp π B a b).IsPositive)
    (hYmpos : ((M + ε) • (1 : stageBocaH m (EuclideanSpace ℝ (Fin d)) ρ v hv_norm →L[ℝ]
        stageBocaH m (EuclideanSpace ℝ (Fin d)) ρ v hv_norm) +
      stageBocaBilinearOp m hv hB π ρ v hv_norm a b).IsPositive) (k : ℕ) :
    Frame.τ ((M • (1 : Frame.Mat d) + coords d (bilinearOp π B a b)) ^ k) ≤
      Frame.τ ((stageBocaUCP m π ρ v hv_norm).matrix
        (((M + ε) • (1 : stageBocaH m (EuclideanSpace ℝ (Fin d)) ρ v hv_norm →L[ℝ]
            stageBocaH m (EuclideanSpace ℝ (Fin d)) ρ v hv_norm) +
          stageBocaBilinearOp m hv hB π ρ v hv_norm a b) ^ k)) :=
  tau_pow_le_ucp_of_norm_sub_le (stageBocaUCP m π ρ v hv_norm)
    (stageBocaBilinearOp_isSelfAdjoint m hv hB π ρ v hv_norm ha hb)
    ((norm_sub_stageBocaUCP_lift_le m hv hB π ρ v hv_norm a b).trans hε)
    hYpos hYmpos k

/-- Concrete `lem:lift` (`eq:dilationmoment`) shifted trace-power transfer for `stageBoca` at the
exact stage-`m` perturbation `ε_m = 2 * ‖π b‖ * (6 / ((m + 1) * Degree8.scale))`. -/
theorem stageBoca_shifted_trace_pow_le {d : ℕ}
    {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A]
    {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]
    (m : ℕ) {B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hv : IsSelfAdjoint B) (hB : ‖B‖ ≤ 2)
    (π : A →⋆ₐ[ℝ] (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (ρ : A →⋆ₐ[ℝ] (D →L[ℝ] D)) (v : D) (hv_norm : ‖v‖ = 1)
    {a b : A} (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b)
    {M : ℝ}
    (hYpos : (M • (1 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) +
      bilinearOp π B a b).IsPositive)
    (hYmpos : ((M + 2 * ‖π b‖ * (6 / ((m + 1 : ℝ) * Degree8.scale))) •
        (1 : stageBocaH m (EuclideanSpace ℝ (Fin d)) ρ v hv_norm →L[ℝ]
          stageBocaH m (EuclideanSpace ℝ (Fin d)) ρ v hv_norm) +
      stageBocaBilinearOp m hv hB π ρ v hv_norm a b).IsPositive) (k : ℕ) :
    Frame.τ ((M • (1 : Frame.Mat d) + coords d (bilinearOp π B a b)) ^ k) ≤
      Frame.τ ((stageBocaUCP m π ρ v hv_norm).matrix
        (((M + 2 * ‖π b‖ * (6 / ((m + 1 : ℝ) * Degree8.scale))) •
            (1 : stageBocaH m (EuclideanSpace ℝ (Fin d)) ρ v hv_norm →L[ℝ]
              stageBocaH m (EuclideanSpace ℝ (Fin d)) ρ v hv_norm) +
          stageBocaBilinearOp m hv hB π ρ v hv_norm a b) ^ k)) :=
  stageBoca_shifted_trace_pow_le_of_le m hv hB π ρ v hv_norm ha hb le_rfl hYpos hYmpos k

/-- Explicit stage-index threshold making the `stageBoca` perturbation error at most `Δ`. -/
theorem stageBoca_error_le_of_ge {R Δ : ℝ} (hΔ : 0 < Δ) {m : ℕ}
    (hm : 12 * R / (Degree8.scale * Δ) ≤ (m + 1 : ℝ)) :
    2 * R * (6 / ((m + 1 : ℝ) * Degree8.scale)) ≤ Δ := by
  have hs : 0 < Degree8.scale := scale_pos
  have hm_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
  have h1 : 12 * R ≤ (m + 1 : ℝ) * (Degree8.scale * Δ) :=
    (div_le_iff₀ (mul_pos hs hΔ)).mp hm
  rw [show 2 * R * (6 / ((m + 1 : ℝ) * Degree8.scale)) =
      (12 * R) / ((m + 1 : ℝ) * Degree8.scale) by ring,
    div_le_iff₀ (mul_pos hm_pos hs)]
  linarith

/-- The `stageBoca` bilinear perturbation error vanishes as `m → ∞`. -/
theorem stageBoca_error_tendsto (R : ℝ) :
    Tendsto (fun m : ℕ => 2 * R * (6 / ((m + 1 : ℝ) * Degree8.scale))) atTop (𝓝 0) := by
  simpa only [mul_zero] using stageCoord_error_bound_tendsto.const_mul (2 * R)

end StageBocaLift

/-! ## Row 7 (`0.66605`) end-to-end bridge and frame-state limsup transfer -/

section Row7AndFrameBridge

/-- Concrete Euclidean space of dimension `|D(ZMod p)|` for the prime `p`. -/
abbrev LocalH (p : ℕ) [Fact p.Prime] : Type :=
  EuclideanSpace ℝ (Fin (Spectral.localSet (ZMod p)).card)

/-- Canonical bijection between `Spectral.localSet (ZMod p)` and `Fin |D(ZMod p)|`. -/
def localEquiv (p : ℕ) [Fact p.Prime] :
    Spectral.localSet (ZMod p) ≃ Fin (Spectral.localSet (ZMod p)).card :=
  Fintype.equivFinOfCardEq (Fintype.card_coe (Spectral.localSet (ZMod p)))

/-- Reindex a matrix on `Spectral.localSet (ZMod p)` to a `Frame.Mat`. -/
def reindexLocal (p : ℕ) [Fact p.Prime]
    (A : Matrix (Spectral.localSet (ZMod p)) (Spectral.localSet (ZMod p)) ℝ) :
    Frame.Mat (Spectral.localSet (ZMod p)).card :=
  Matrix.submatrix A (localEquiv p).symm (localEquiv p).symm

/-- The Row 7 (`0.66605`) sign-space forcing operator at prime `p`. -/
def row7SignOp (p : ℕ) [Fact p.Prime] :
    Matrix (Spectral.localSet (ZMod p)) (Spectral.localSet (ZMod p)) ℝ :=
  Quartet.signOp (608788268242 / 1000000000000) (18185 / 1000000000000)
    ((13878429826 / 1000000000000) / (1497 / 1000))
    ((92075206593 / 1000000000000) / (1497 / 1000)) p

theorem row7SignOp_isHermitian {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1) :
    (row7SignOp p).IsHermitian :=
  signOp_isHermitian hp4

private lemma reindexLocal_one (p : ℕ) [Fact p.Prime] :
    reindexLocal p 1 = 1 := by
  ext i j
  simp only [reindexLocal, Matrix.submatrix_apply, Matrix.one_apply,
    (localEquiv p).symm.injective.eq_iff]

private lemma reindexLocal_add (p : ℕ) [Fact p.Prime]
    (A B : Matrix (Spectral.localSet (ZMod p)) (Spectral.localSet (ZMod p)) ℝ) :
    reindexLocal p (A + B) = reindexLocal p A + reindexLocal p B := rfl

private lemma reindexLocal_smul (p : ℕ) [Fact p.Prime] (r : ℝ)
    (A : Matrix (Spectral.localSet (ZMod p)) (Spectral.localSet (ZMod p)) ℝ) :
    reindexLocal p (r • A) = r • reindexLocal p A := rfl

private lemma reindexLocal_mul (p : ℕ) [Fact p.Prime]
    (A B : Matrix (Spectral.localSet (ZMod p)) (Spectral.localSet (ZMod p)) ℝ) :
    reindexLocal p (A * B) = reindexLocal p A * reindexLocal p B := by
  ext i j
  simp only [reindexLocal, Matrix.submatrix_apply, Matrix.mul_apply]
  exact (Equiv.sum_comp (localEquiv p).symm
    (fun x => A ((localEquiv p).symm i) x * B x ((localEquiv p).symm j))).symm

private lemma reindexLocal_pow (p : ℕ) [Fact p.Prime]
    (A : Matrix (Spectral.localSet (ZMod p)) (Spectral.localSet (ZMod p)) ℝ) (k : ℕ) :
    reindexLocal p (A ^ k) = (reindexLocal p A) ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, reindexLocal_one]
  | succ k ih => rw [pow_succ, pow_succ, reindexLocal_mul, ih]

private lemma trace_reindexLocal (p : ℕ) [Fact p.Prime]
    (A : Matrix (Spectral.localSet (ZMod p)) (Spectral.localSet (ZMod p)) ℝ) :
    (reindexLocal p A).trace = A.trace := by
  simp only [Matrix.trace, Matrix.diag, reindexLocal, Matrix.submatrix_apply]
  exact Equiv.sum_comp (localEquiv p).symm (fun x => A x x)

private lemma isPositive_of_lower_eigenvalues {p : ℕ} [Fact p.Prime]
    {A : Matrix (Spectral.localSet (ZMod p)) (Spectral.localSet (ZMod p)) ℝ}
    (hA : A.IsHermitian) {M : ℝ} (hlow : ∀ i, -M ≤ hA.eigenvalues i)
    {Y : LocalH p →L[ℝ] LocalH p}
    (hY : coords (Spectral.localSet (ZMod p)).card Y = reindexLocal p A) :
    (M • (1 : LocalH p →L[ℝ] LocalH p) + Y).IsPositive := by
  let U : Matrix (Spectral.localSet (ZMod p)) (Spectral.localSet (ZMod p)) ℝ :=
    hA.eigenvectorUnitary
  have hspec : A = U * Matrix.diagonal hA.eigenvalues * Uᴴ := by
    have h := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at h
    simpa only [RCLike.ofReal_real_eq_id, Function.id_comp] using h
  have hUU : U * Uᴴ = 1 := by
    simpa only [U, Unitary.coe_star, Matrix.star_eq_conjTranspose] using
      Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hMA : M • (1 : Matrix (Spectral.localSet (ZMod p)) (Spectral.localSet (ZMod p)) ℝ) + A =
      U * Matrix.diagonal (fun i => M + hA.eigenvalues i) * Uᴴ := by
    have hdiag : Matrix.diagonal (fun i => M + hA.eigenvalues i) =
        M • (1 : Matrix (Spectral.localSet (ZMod p)) (Spectral.localSet (ZMod p)) ℝ) +
          Matrix.diagonal hA.eigenvalues := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp
      · simp [hij]
    rw [hdiag, Matrix.mul_add, Matrix.add_mul, mul_smul_comm, smul_mul_assoc, Matrix.mul_one,
      hUU, ← hspec]
  have hreindex_diag (f : Spectral.localSet (ZMod p) → ℝ) :
      reindexLocal p (Matrix.diagonal f) = Matrix.diagonal (f ∘ (localEquiv p).symm) := by
    ext i j
    simp only [reindexLocal, Matrix.submatrix_apply, Matrix.diagonal_apply, Function.comp_apply,
      (localEquiv p).symm.injective.eq_iff]
  have hreindex_conj : reindexLocal p Uᴴ = (reindexLocal p U)ᴴ := by
    ext i j
    rfl
  have hpsd : (reindexLocal p (M • 1 + A)).PosSemidef := by
    rw [hMA, reindexLocal_mul, reindexLocal_mul, hreindex_diag, hreindex_conj]
    have hd : (Matrix.diagonal
        (fun j => M + hA.eigenvalues ((localEquiv p).symm j))).PosSemidef :=
      Matrix.posSemidef_diagonal_iff.mpr fun j => by linarith [hlow ((localEquiv p).symm j)]
    exact hd.mul_mul_conjTranspose_same (reindexLocal p U)
  have hcoords : coords (Spectral.localSet (ZMod p)).card
      (M • (1 : LocalH p →L[ℝ] LocalH p) + Y) = reindexLocal p (M • 1 + A) := by
    rw [map_add, map_smul, map_one, hY, reindexLocal_add, reindexLocal_smul, reindexLocal_one]
  exact (coords_positive _).mp (hcoords ▸ hpsd)

theorem z_lt_row7Threshold :
    (Degree8.z : ℝ) < 393460531394 / 1000000000000 := by
  norm_num [Degree8.z]

theorem row7ForcingValue_eq_explicit :
    row7ForcingValue =
      (3 / 4 + 2 * ((92075206593 / 1000000000000 : ℝ) / (1497 / 1000))) *
          (66605 / 100000 : ℝ) ^ 2 +
        (18185 / 1000000000000 + (13878429826 / 1000000000000) / (1497 / 1000)) *
          (66605 / 100000) := by
  unfold row7ForcingValue
  norm_num [Degree8.eta, Degree8.gam, Degree8.lam, Degree8.scale]

theorem row7Threshold_lt_row7ForcingValue :
    (393460531394 / 1000000000000 : ℝ) < row7ForcingValue := by
  have hm := Degree8.dilation_forcing_margin
  unfold row7ForcingValue
  have hz : (Degree8.z : ℝ) + 1 / 10 ^ 12 = 393460531394 / 1000000000000 := by
    norm_num [Degree8.z]
  linarith

/-- Single-stage Row 7 (`0.66605`) bound from `Higher.NontrivialMellinBound`, a concrete
`stageBoca` realization of `row7SignOp`, and shifted-moment control at one stage `m` whose
perturbed edge lies at or below `393460531394 / 1000000000000`. -/
theorem row7_bound_of_boca_single_stage
    {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A]
    {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]
    (hm : Higher.NontrivialMellinBound)
    (ρ : A →⋆ₐ[ℝ] (D →L[ℝ] D)) (v : D) (hv_norm : ‖v‖ = 1)
    {a b : A} (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b)
    (B : ∀ (p : ℕ) [Fact p.Prime], p % 4 = 1 → (LocalH p →L[ℝ] LocalH p))
    (hB_sa : ∀ (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1), IsSelfAdjoint (B p hp4))
    (hB_norm : ∀ (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1), ‖B p hp4‖ ≤ 2)
    (π : ∀ (p : ℕ) [Fact p.Prime], p % 4 = 1 → (A →⋆ₐ[ℝ] (LocalH p →L[ℝ] LocalH p)))
    {R : ℝ}
    (hπb : ∀ (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1), ‖π p hp4 b‖ ≤ R)
    (hsign : ∀ (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1),
      coords (Spectral.localSet (ZMod p)).card (bilinearOp (π p hp4) (B p hp4) a b) =
        reindexLocal p (row7SignOp p))
    (m : ℕ) {M e_m C : ℝ}
    (hMe : 0 < M + (e_m + 2 * R * (6 / ((m + 1 : ℝ) * Degree8.scale))))
    (hC : 0 < C)
    (he : e_m + 2 * R * (6 / ((m + 1 : ℝ) * Degree8.scale)) ≤ 393460531394 / 1000000000000)
    (hlow : ∀ (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1) (i : Spectral.localSet (ZMod p)),
      -M ≤ (row7SignOp_isHermitian hp4).eigenvalues i)
    (hYmpos : ∀ (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1),
      ((M + 2 * R * (6 / ((m + 1 : ℝ) * Degree8.scale))) •
          (1 : stageBocaH m (LocalH p) ρ v hv_norm →L[ℝ] stageBocaH m (LocalH p) ρ v hv_norm) +
        stageBocaBilinearOp m (hB_sa p hp4) (hB_norm p hp4) (π p hp4) ρ v hv_norm a b).IsPositive)
    (hupper : ∀ K : ℝ, 0 < K → ∃ N : ℕ,
      ∀ (p : ℕ) [Fact p.Prime], N ≤ p → ∀ (hp4 : p % 4 = 1),
        let k := ⌈K * Real.log (Real.log p)⌉₊
        Frame.τ ((stageBocaUCP m (π p hp4) ρ v hv_norm).matrix
            (((M + 2 * R * (6 / ((m + 1 : ℝ) * Degree8.scale))) •
                (1 : stageBocaH m (LocalH p) ρ v hv_norm →L[ℝ]
                  stageBocaH m (LocalH p) ρ v hv_norm) +
              stageBocaBilinearOp m (hB_sa p hp4) (hB_norm p hp4) (π p hp4)
                ρ v hv_norm a b) ^ k)) ≤
          (M + (e_m + 2 * R * (6 / ((m + 1 : ℝ) * Degree8.scale)))) ^ k + C ^ k / Real.sqrt p) :
    paleyCliqueConst < ((66605 / 100000 : ℝ) : EReal) := by
  refine dilation_bound_of_shifted_moments (Higher.mellinUniformBound_of_nontrivial hm)
    hMe hC he hlow fun K hK => ?_
  obtain ⟨N, hN⟩ := hupper K hK
  refine ⟨N, fun p _ hNp hp4 => ?_⟩
  let k := ⌈K * Real.log (Real.log p)⌉₊
  have hposY : (M • (1 : LocalH p →L[ℝ] LocalH p) +
      bilinearOp (π p hp4) (B p hp4) a b).IsPositive :=
    isPositive_of_lower_eigenvalues (row7SignOp_isHermitian hp4) (hlow p hp4) (hsign p hp4)
  have hε : 2 * ‖π p hp4 b‖ * (6 / ((m + 1 : ℝ) * Degree8.scale)) ≤
      2 * R * (6 / ((m + 1 : ℝ) * Degree8.scale)) := by
    have hscale : 0 ≤ 6 / ((m + 1 : ℝ) * Degree8.scale) := by
      have hs := scale_pos
      positivity
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hπb p hp4) (by norm_num)) hscale
  have hlift := stageBoca_shifted_trace_pow_le_of_le m (hB_sa p hp4) (hB_norm p hp4) (π p hp4)
    ρ v hv_norm ha hb hε hposY (hYmpos p hp4) k
  have htr : ((M • (1 : Matrix (Spectral.localSet (ZMod p)) (Spectral.localSet (ZMod p)) ℝ) +
        row7SignOp p) ^ k).trace / (Spectral.localSet (ZMod p)).card =
      Frame.τ ((M • (1 : Frame.Mat (Spectral.localSet (ZMod p)).card) +
        coords (Spectral.localSet (ZMod p)).card (bilinearOp (π p hp4) (B p hp4) a b)) ^ k) := by
    unfold Frame.τ
    rw [hsign p hp4, ← reindexLocal_one p, ← reindexLocal_smul p, ← reindexLocal_add p,
      ← reindexLocal_pow p, trace_reindexLocal p]
  change ((M • (1 : Matrix (Spectral.localSet (ZMod p)) (Spectral.localSet (ZMod p)) ℝ) +
      row7SignOp p) ^ k).trace / (Spectral.localSet (ZMod p)).card ≤ _
  rw [htr]
  exact hlift.trans (hN p hNp hp4)

/-- End-to-end Row 7 (`0.66605`) bound from `Higher.NontrivialMellinBound` and asymptotic
`stageBoca` dilated shifted-moment bounds with limiting edge `e < 393460531394 / 1000000000000`
(for example `e = Degree8.z`). -/
theorem row7_bound_of_boca_dilated_moments
    {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A]
    {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]
    (hm : Higher.NontrivialMellinBound)
    (ρ : A →⋆ₐ[ℝ] (D →L[ℝ] D)) (v : D) (hv_norm : ‖v‖ = 1)
    {a b : A} (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b)
    (B : ∀ (p : ℕ) [Fact p.Prime], p % 4 = 1 → (LocalH p →L[ℝ] LocalH p))
    (hB_sa : ∀ (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1), IsSelfAdjoint (B p hp4))
    (hB_norm : ∀ (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1), ‖B p hp4‖ ≤ 2)
    (π : ∀ (p : ℕ) [Fact p.Prime], p % 4 = 1 → (A →⋆ₐ[ℝ] (LocalH p →L[ℝ] LocalH p)))
    {R : ℝ}
    (hπb : ∀ (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1), ‖π p hp4 b‖ ≤ R)
    (hsign : ∀ (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1),
      coords (Spectral.localSet (ZMod p)).card (bilinearOp (π p hp4) (B p hp4) a b) =
        reindexLocal p (row7SignOp p))
    {M e : ℝ} {e_seq : ℕ → ℝ}
    (he_lim : Tendsto e_seq atTop (𝓝 e))
    (he_lt : e < 393460531394 / 1000000000000)
    (hMe : 0 < M + e)
    (hlow : ∀ (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1) (i : Spectral.localSet (ZMod p)),
      -M ≤ (row7SignOp_isHermitian hp4).eigenvalues i)
    (hstage : ∀ᶠ m : ℕ in atTop, ∃ C : ℝ, 0 < C ∧
      (∀ (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1),
        ((M + 2 * R * (6 / ((m + 1 : ℝ) * Degree8.scale))) •
            (1 : stageBocaH m (LocalH p) ρ v hv_norm →L[ℝ] stageBocaH m (LocalH p) ρ v hv_norm) +
          stageBocaBilinearOp m (hB_sa p hp4) (hB_norm p hp4) (π p hp4)
            ρ v hv_norm a b).IsPositive) ∧
      (∀ K : ℝ, 0 < K → ∃ N : ℕ,
        ∀ (p : ℕ) [Fact p.Prime], N ≤ p → ∀ (hp4 : p % 4 = 1),
          let k := ⌈K * Real.log (Real.log p)⌉₊
          Frame.τ ((stageBocaUCP m (π p hp4) ρ v hv_norm).matrix
              (((M + 2 * R * (6 / ((m + 1 : ℝ) * Degree8.scale))) •
                  (1 : stageBocaH m (LocalH p) ρ v hv_norm →L[ℝ]
                    stageBocaH m (LocalH p) ρ v hv_norm) +
                stageBocaBilinearOp m (hB_sa p hp4) (hB_norm p hp4) (π p hp4)
                  ρ v hv_norm a b) ^ k)) ≤
            (M + (e_seq m + 2 * R * (6 / ((m + 1 : ℝ) * Degree8.scale)))) ^ k +
              C ^ k / Real.sqrt p)) :
    paleyCliqueConst < ((66605 / 100000 : ℝ) : EReal) := by
  have hsum_lim : Tendsto (fun m : ℕ =>
      e_seq m + 2 * R * (6 / ((m + 1 : ℝ) * Degree8.scale))) atTop (𝓝 e) := by
    simpa only [add_zero] using he_lim.add (stageBoca_error_tendsto R)
  have hlt1 := hsum_lim.eventually (gt_mem_nhds he_lt)
  have hlt2 := hsum_lim.eventually (lt_mem_nhds (by linarith : -M < e))
  obtain ⟨m, ⟨C, hC, hYmpos, hupper⟩, hm1, hm2⟩ := (hstage.and (hlt1.and hlt2)).exists
  exact row7_bound_of_boca_single_stage hm ρ v hv_norm ha hb B hB_sa hB_norm π hπb hsign m
    (by linarith) hC hm1.le hlow hYmpos hupper

/-- Full-margin Row 7 (`0.66605`) bound exploiting the entire forcing slack of
`Degree8.dilation_forcing_margin` (`e < row7ForcingValue`), via `stageBoca` shifted moments,
`Higher.NontrivialMellinBound`, and `Quartet.paleyCliqueConst_lt_of_forcing_threshold`. -/
theorem row7_bound_of_boca_dilated_moments_of_lt_forcing
    {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A]
    {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]
    (hm : Higher.NontrivialMellinBound)
    (ρ : A →⋆ₐ[ℝ] (D →L[ℝ] D)) (v : D) (hv_norm : ‖v‖ = 1)
    {a b : A} (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b)
    (B : ∀ (p : ℕ) [Fact p.Prime], p % 4 = 1 → (LocalH p →L[ℝ] LocalH p))
    (hB_sa : ∀ (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1), IsSelfAdjoint (B p hp4))
    (hB_norm : ∀ (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1), ‖B p hp4‖ ≤ 2)
    (π : ∀ (p : ℕ) [Fact p.Prime], p % 4 = 1 → (A →⋆ₐ[ℝ] (LocalH p →L[ℝ] LocalH p)))
    {R : ℝ}
    (hπb : ∀ (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1), ‖π p hp4 b‖ ≤ R)
    (hsign : ∀ (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1),
      coords (Spectral.localSet (ZMod p)).card (bilinearOp (π p hp4) (B p hp4) a b) =
        reindexLocal p (row7SignOp p))
    {M e : ℝ} {e_seq : ℕ → ℝ}
    (he_lim : Tendsto e_seq atTop (𝓝 e))
    (he_lt : e < row7ForcingValue)
    (hMe : 0 < M + e)
    (hlow : ∀ (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1) (i : Spectral.localSet (ZMod p)),
      -M ≤ (row7SignOp_isHermitian hp4).eigenvalues i)
    (hstage : ∀ᶠ m : ℕ in atTop, ∃ C : ℝ, 0 < C ∧
      (∀ (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1),
        ((M + 2 * R * (6 / ((m + 1 : ℝ) * Degree8.scale))) •
            (1 : stageBocaH m (LocalH p) ρ v hv_norm →L[ℝ] stageBocaH m (LocalH p) ρ v hv_norm) +
          stageBocaBilinearOp m (hB_sa p hp4) (hB_norm p hp4) (π p hp4)
            ρ v hv_norm a b).IsPositive) ∧
      (∀ K : ℝ, 0 < K → ∃ N : ℕ,
        ∀ (p : ℕ) [Fact p.Prime], N ≤ p → ∀ (hp4 : p % 4 = 1),
          let k := ⌈K * Real.log (Real.log p)⌉₊
          Frame.τ ((stageBocaUCP m (π p hp4) ρ v hv_norm).matrix
              (((M + 2 * R * (6 / ((m + 1 : ℝ) * Degree8.scale))) •
                  (1 : stageBocaH m (LocalH p) ρ v hv_norm →L[ℝ]
                    stageBocaH m (LocalH p) ρ v hv_norm) +
                stageBocaBilinearOp m (hB_sa p hp4) (hB_norm p hp4) (π p hp4)
                  ρ v hv_norm a b) ^ k)) ≤
            (M + (e_seq m + 2 * R * (6 / ((m + 1 : ℝ) * Degree8.scale)))) ^ k +
              C ^ k / Real.sqrt p)) :
    paleyCliqueConst < ((66605 / 100000 : ℝ) : EReal) := by
  have hsum_lim : Tendsto (fun m : ℕ =>
      e_seq m + 2 * R * (6 / ((m + 1 : ℝ) * Degree8.scale))) atTop (𝓝 e) := by
    simpa only [add_zero] using he_lim.add (stageBoca_error_tendsto R)
  have hlt1 := hsum_lim.eventually (gt_mem_nhds he_lt)
  have hlt2 := hsum_lim.eventually (lt_mem_nhds (by linarith : -M < e))
  obtain ⟨m, ⟨C, hC, hYmpos, hupper⟩, hm1, hm2⟩ := (hstage.and (hlt1.and hlt2)).exists
  let e' : ℝ := e_seq m + 2 * R * (6 / ((m + 1 : ℝ) * Degree8.scale))
  have hMe' : 0 < M + e' := by dsimp only [e']; linarith
  have hmargin : e' <
      (3 / 4 + 2 * ((92075206593 / 1000000000000 : ℝ) / (1497 / 1000))) *
          (66605 / 100000 : ℝ) ^ 2 +
        (18185 / 1000000000000 + (13878429826 / 1000000000000) / (1497 / 1000)) *
          (66605 / 100000) := by
    rw [← row7ForcingValue_eq_explicit]
    exact hm1
  have hedge : SignSpaceEdgeAt (608788268242 / 1000000000000) (18185 / 1000000000000)
      ((13878429826 / 1000000000000) / (1497 / 1000))
      ((92075206593 / 1000000000000) / (1497 / 1000)) e' := by
    refine signSpaceEdgeAt_of_shifted_upper_bound hMe' hC hlow fun K hK => ?_
    obtain ⟨N, hN⟩ := hupper K hK
    refine ⟨N, fun p _ hNp hp4 => ?_⟩
    let k := ⌈K * Real.log (Real.log p)⌉₊
    have hposY : (M • (1 : LocalH p →L[ℝ] LocalH p) +
        bilinearOp (π p hp4) (B p hp4) a b).IsPositive :=
      isPositive_of_lower_eigenvalues (row7SignOp_isHermitian hp4) (hlow p hp4) (hsign p hp4)
    have hε : 2 * ‖π p hp4 b‖ * (6 / ((m + 1 : ℝ) * Degree8.scale)) ≤
        2 * R * (6 / ((m + 1 : ℝ) * Degree8.scale)) := by
      have hscale : 0 ≤ 6 / ((m + 1 : ℝ) * Degree8.scale) := by
        have hs := scale_pos
        positivity
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hπb p hp4) (by norm_num)) hscale
    have hlift := stageBoca_shifted_trace_pow_le_of_le m (hB_sa p hp4) (hB_norm p hp4) (π p hp4)
      ρ v hv_norm ha hb hε hposY (hYmpos p hp4) k
    have htr : ((M • (1 : Matrix (Spectral.localSet (ZMod p)) (Spectral.localSet (ZMod p)) ℝ) +
          row7SignOp p) ^ k).trace / (Spectral.localSet (ZMod p)).card =
        Frame.τ ((M • (1 : Frame.Mat (Spectral.localSet (ZMod p)).card) +
          coords (Spectral.localSet (ZMod p)).card (bilinearOp (π p hp4) (B p hp4) a b)) ^ k) := by
      unfold Frame.τ
      rw [hsign p hp4, ← reindexLocal_one p, ← reindexLocal_smul p, ← reindexLocal_add p,
        ← reindexLocal_pow p, trace_reindexLocal p]
    change ((M • (1 : Matrix (Spectral.localSet (ZMod p)) (Spectral.localSet (ZMod p)) ℝ) +
        row7SignOp p) ^ k).trace / (Spectral.localSet (ZMod p)).card ≤ _
    rw [htr]
    exact hlift.trans (hN p hNp hp4)
  exact paleyCliqueConst_lt_of_forcing_threshold (by norm_num) (by positivity) (by positivity)
    (by norm_num) hmargin
    (Higher.forcingNormBound_of_nontrivialMellin _ _ _ _ hm)
    (Higher.mixedFormVanishes_of_nontrivialMellin (by norm_num) hm) hedge

/-- Finite-dimensional `UCP2` frame-state limsup bound directly invoking
`Tree.Frame.state_norm_limsup_le` via `frame_map`. -/
theorem ucp2_matrix_frame_limsup_le {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop)
    {d n : ℕ → ℕ} {C_F C_B R : ℝ} (hR : 0 ≤ R)
    {W : ∀ p, Frame.Mat (n p)} {Y : ∀ p, Frame.Mat (d p)}
    (Λ : ∀ p, UCP2 (EuclideanSpace ℝ (Fin (d p))) (EuclideanSpace ℝ (Fin (n p))))
    (hframe : ∀ᶠ p in l, (W p).PosSemidef ∧ Frame.τ (W p) = 1 ∧
      Frame.τ (W p ^ 2) ≤ C_F * Real.log p)
    (htrace : ∀ K : ℝ, 0 < K → ∀ᶠ p in l,
      let k := Frame.momentOrder K p
      Frame.τ ((Λ p).matrix ((coords (d p)).symm (((Y p)ᵀ * Y p) ^ (2 * k)))) ≤
        R ^ (4 * k) + C_B ^ (2 * k) / Real.sqrt p) :
    limsup (fun p => |Frame.τ (W p * (Λ p).matrix ((coords (d p)).symm (Y p)))|) l ≤ R := by
  let Ψ : ∀ p, Frame.Mat (d p) →ₗ[ℝ] Frame.Mat (n p) :=
    fun p => (Λ p).matrix.comp toEuclideanCLM.toAlgEquiv.toLinearMap
  have hmap : ∀ᶠ p in l, Ψ p 1 = 1 ∧ Ψ p (Y p)ᵀ = (Ψ p (Y p))ᵀ ∧
      (∀ A, A.PosSemidef → (Ψ p A).PosSemidef) ∧
      (∀ A, A.IsHermitian → (Ψ p (A ^ 2) - (Ψ p A) ^ 2).PosSemidef) :=
    Eventually.of_forall fun p => frame_map (Λ p) (Y p)
  exact Frame.state_norm_limsup_le (W := W) (Y := Y) (Ψ := Ψ) (C_B := C_B)
    hframe hmap hl hR htrace

/-- Companion frame-state limsup bound for concrete `stageBoca` dilated frames, combining
`stageBoca_frame_moment_chain` with `Tree.Frame.root_limsup_le`. -/
theorem stageBoca_frame_limsup_le {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop)
    {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A]
    {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]
    (m : ℕ) (ρ : A →⋆ₐ[ℝ] (D →L[ℝ] D)) (v : D) (hv_norm : ‖v‖ = 1)
    {n : ℕ → ℕ} {C_F C_B R : ℝ} (hR : 0 ≤ R)
    {W : ∀ p, Frame.Mat (n p)}
    (π : ∀ p, A →⋆ₐ[ℝ] (EuclideanSpace ℝ (Fin (n p)) →L[ℝ] EuclideanSpace ℝ (Fin (n p))))
    (Y : ∀ p, stageBocaH m (EuclideanSpace ℝ (Fin (n p))) ρ v hv_norm →L[ℝ]
      stageBocaH m (EuclideanSpace ℝ (Fin (n p))) ρ v hv_norm)
    (hframe : ∀ᶠ p in l, (W p).PosSemidef ∧ Frame.τ (W p) = 1 ∧
      Frame.τ (W p ^ 2) ≤ C_F * Real.log p)
    (htrace : ∀ K : ℝ, 0 < K → ∀ᶠ p in l,
      let k := Frame.momentOrder K p
      Frame.τ ((stageBocaUCP m (π p) ρ v hv_norm).matrix
          (((Y p).adjoint * Y p) ^ (2 * k))) ≤
        R ^ (4 * k) + C_B ^ (2 * k) / Real.sqrt p) :
    limsup (fun p =>
      |Frame.τ (W p * (stageBocaUCP m (π p) ρ v hv_norm).matrix (Y p))|) l ≤ R := by
  refine Frame.root_limsup_le (C_F := C_F) (C_B := C_B) hl hR fun K hK => ?_
  filter_upwards [hframe, htrace K hK] with p hf ht
  obtain ⟨hW, hτ, hW2⟩ := hf
  set k := Frame.momentOrder K p
  have hchain := stageBoca_frame_moment_chain m (π p) ρ v hv_norm hW hτ (Y p) k
  have hW2_nn : 0 ≤ Frame.τ (W p ^ 2) :=
    div_nonneg (hW.pow 2).trace_nonneg (Nat.cast_nonneg _)
  have hB_pos : (((Y p).adjoint * Y p) ^ (2 * k)).IsPositive :=
    positive_power (isPositive_adjoint_comp_self (Y p)) (2 * k)
  have htr_nn : 0 ≤ Frame.τ ((stageBocaUCP m (π p) ρ v hv_norm).matrix
      (((Y p).adjoint * Y p) ^ (2 * k))) :=
    div_nonneg ((stageBocaUCP m (π p) ρ v hv_norm).matrix_positive hB_pos).trace_nonneg
      (Nat.cast_nonneg _)
  have hsq : |Frame.τ (W p * (stageBocaUCP m (π p) ρ v hv_norm).matrix (Y p))| ^ (4 * k) ≤
      Frame.τ (W p ^ 2) *
        Frame.τ ((stageBocaUCP m (π p) ρ v hv_norm).matrix
          (((Y p).adjoint * Y p) ^ (2 * k))) := by
    rw [show 4 * k = 2 * k * 2 by omega, pow_mul]
    exact (pow_le_pow_left₀ (by positivity) hchain 2).trans_eq
      (Real.sq_sqrt (mul_nonneg hW2_nn htr_nn))
  exact hsq.trans (mul_le_mul hW2 ht htr_nn (hW2_nn.trans hW2))

/-- A normalized positive semidefinite matrix frame defines a contraction on bounded operators. -/
theorem abs_tau_mul_coords_le_opNorm {d : ℕ} {W : Frame.Mat d}
    (hW : W.PosSemidef) (hτ : Frame.τ W = 1)
    (E : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    |Frame.τ (W * coords d E)| ≤ ‖E‖ := by
  have h1iso :
      (1 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)).adjoint.comp
        (1 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) = 1 := by
    rw [← star_eq_adjoint, star_one]
    rfl
  let IdUCP : UCP2 (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) :=
    stinespring_ucp2 1 h1iso
  have hid (T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
      IdUCP T = T := by
    refine ContinuousLinearMap.ext fun x => ?_
    change ((1 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)).adjoint.comp
      (T.comp 1)) x = T x
    rw [← star_eq_adjoint, star_one]
    rfl
  have hstate (T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
      frameState IdUCP W T = Frame.τ (W * coords d T) := by
    change Frame.τ (W * coords d (IdUCP T)) = _
    rw [hid T]
  have hsch := frameState_schwarz IdUCP hW hτ E
  have hpos : (‖E‖ ^ 2 • (1 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) -
      E.adjoint * E).IsPositive := by
    refine (isPositive_iff' _).mpr ⟨?_, fun x => ?_⟩
    · exact ((IsSelfAdjoint.all _).smul (IsSelfAdjoint.one _)).sub
        (isPositive_adjoint_comp_self E).isSelfAdjoint
    · rw [real_inner_comm, sub_apply, smul_apply, one_apply_eq_self, inner_sub_right,
        real_inner_smul_right, mul_apply_eq_comp, adjoint_inner_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, sub_nonneg, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (E.le_opNorm x) 2
  have hbound := frameState_positive IdUCP hW _ hpos
  rw [map_sub, map_smul, smul_eq_mul, frameState_one IdUCP hτ, mul_one, sub_nonneg] at hbound
  rw [← hstate E]
  have hsq : |frameState IdUCP W E| ^ 2 ≤ ‖E‖ ^ 2 := hsch.trans hbound
  nlinarith [abs_nonneg (frameState IdUCP W E), norm_nonneg E]

/-- Perturbed frame-state limsup bound for concrete `bilinearOp` operators via `stageBoca`:
combines `norm_sub_stageBocaUCP_lift_le`, `abs_tau_mul_coords_le_opNorm`,
`stageBoca_frame_moment_chain`, and `Tree.Frame.eventually_root_le`. -/
theorem stageBoca_bilinear_frame_limsup_le {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop)
    {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A]
    {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]
    (m : ℕ) (ρ : A →⋆ₐ[ℝ] (D →L[ℝ] D)) (v : D) (hv_norm : ‖v‖ = 1)
    {a b : A} {n : ℕ → ℕ} {C_F C_B R R_b : ℝ} (hR : 0 ≤ R)
    {W : ∀ p, Frame.Mat (n p)}
    (B : ∀ p, EuclideanSpace ℝ (Fin (n p)) →L[ℝ] EuclideanSpace ℝ (Fin (n p)))
    (hB_sa : ∀ p, IsSelfAdjoint (B p)) (hB_norm : ∀ p, ‖B p‖ ≤ 2)
    (π : ∀ p, A →⋆ₐ[ℝ] (EuclideanSpace ℝ (Fin (n p)) →L[ℝ] EuclideanSpace ℝ (Fin (n p))))
    (hπb : ∀ᶠ p in l, ‖π p b‖ ≤ R_b)
    (hframe : ∀ᶠ p in l, (W p).PosSemidef ∧ Frame.τ (W p) = 1 ∧
      Frame.τ (W p ^ 2) ≤ C_F * Real.log p)
    (htrace : ∀ K : ℝ, 0 < K → ∀ᶠ p in l,
      let k := Frame.momentOrder K p
      let Ym := stageBocaBilinearOp m (hB_sa p) (hB_norm p) (π p) ρ v hv_norm a b
      Frame.τ ((stageBocaUCP m (π p) ρ v hv_norm).matrix ((Ym.adjoint * Ym) ^ (2 * k))) ≤
        R ^ (4 * k) + C_B ^ (2 * k) / Real.sqrt p) :
    limsup (fun p => |Frame.τ (W p * coords (n p) (bilinearOp (π p) (B p) a b))|) l ≤
      R + 2 * R_b * (6 / ((m + 1 : ℝ) * Degree8.scale)) := by
  let c : ℝ := 2 * R_b * (6 / ((m + 1 : ℝ) * Degree8.scale))
  have ht : Tendsto (fun K : ℝ => 1 / (4 * K)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 4))
  have he : Tendsto (fun K : ℝ => Real.exp (1 / (4 * K)) * R + c) atTop (𝓝 (R + c)) := by
    simpa using (ht.rexp.mul_const R).add_const c
  refine ge_of_tendsto he ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with K hK
  refine le_of_forall_pos_le_add fun ε hε => ?_
  refine limsup_le_of_le (isCoboundedUnder_le_of_le l fun _ => abs_nonneg _) ?_
  have hpow : ∀ᶠ p in l, let k := Frame.momentOrder K p
      let Ym := stageBocaBilinearOp m (hB_sa p) (hB_norm p) (π p) ρ v hv_norm a b
      |Frame.τ (W p * (stageBocaUCP m (π p) ρ v hv_norm).matrix Ym)| ^ (4 * k) ≤
        C_F * Real.log p * (R ^ (4 * k) + C_B ^ (2 * k) / Real.sqrt p) := by
    filter_upwards [hframe, htrace K hK] with p hf ht'
    obtain ⟨hW, hτ, hW2⟩ := hf
    set k := Frame.momentOrder K p
    let Ym := stageBocaBilinearOp m (hB_sa p) (hB_norm p) (π p) ρ v hv_norm a b
    have hchain := stageBoca_frame_moment_chain m (π p) ρ v hv_norm hW hτ Ym k
    have hW2_nn : 0 ≤ Frame.τ (W p ^ 2) :=
      div_nonneg (hW.pow 2).trace_nonneg (Nat.cast_nonneg _)
    have hB_pos : ((Ym.adjoint * Ym) ^ (2 * k)).IsPositive :=
      positive_power (isPositive_adjoint_comp_self Ym) (2 * k)
    have htr_nn : 0 ≤ Frame.τ ((stageBocaUCP m (π p) ρ v hv_norm).matrix
        ((Ym.adjoint * Ym) ^ (2 * k))) :=
      div_nonneg ((stageBocaUCP m (π p) ρ v hv_norm).matrix_positive hB_pos).trace_nonneg
        (Nat.cast_nonneg _)
    have hsq : |Frame.τ (W p * (stageBocaUCP m (π p) ρ v hv_norm).matrix Ym)| ^ (4 * k) ≤
        Frame.τ (W p ^ 2) *
          Frame.τ ((stageBocaUCP m (π p) ρ v hv_norm).matrix ((Ym.adjoint * Ym) ^ (2 * k))) := by
      rw [show 4 * k = 2 * k * 2 by omega, pow_mul]
      exact (pow_le_pow_left₀ (by positivity) hchain 2).trans_eq
        (Real.sq_sqrt (mul_nonneg hW2_nn htr_nn))
    exact hsq.trans (mul_le_mul hW2 ht' htr_nn (hW2_nn.trans hW2))
  have hroot := Frame.eventually_root_le (C_F := C_F) (C_B := C_B) hl hK hR hpow hε
  filter_upwards [hframe, hπb, hroot] with p hf hpb hr
  obtain ⟨hW, hτ, _⟩ := hf
  let Y := bilinearOp (π p) (B p) a b
  let Ym := stageBocaBilinearOp m (hB_sa p) (hB_norm p) (π p) ρ v hv_norm a b
  let Φ := stageBocaUCP m (π p) ρ v hv_norm
  have hsplit : Frame.τ (W p * coords (n p) Y) =
      Frame.τ (W p * Φ.matrix Ym) + Frame.τ (W p * coords (n p) (Y - Φ Ym)) := by
    change Frame.τ (W p * coords (n p) Y) =
      Frame.τ (W p * coords (n p) (Φ Ym)) + Frame.τ (W p * coords (n p) (Y - Φ Ym))
    unfold Frame.τ
    rw [map_sub, Matrix.mul_sub, Matrix.trace_sub, sub_div]
    ring
  have herr : |Frame.τ (W p * coords (n p) (Y - Φ Ym))| ≤ c := by
    have h1 := abs_tau_mul_coords_le_opNorm hW hτ (Y - Φ Ym)
    have h2 := norm_sub_stageBocaUCP_lift_le m (hB_sa p) (hB_norm p) (π p) ρ v hv_norm a b
    have hscale : 0 ≤ 6 / ((m + 1 : ℝ) * Degree8.scale) := by
      have hs := scale_pos
      positivity
    have h3 : 2 * ‖π p b‖ * (6 / ((m + 1 : ℝ) * Degree8.scale)) ≤ c :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpb (by norm_num)) hscale
    exact h1.trans (h2.trans h3)
  have htri : |Frame.τ (W p * coords (n p) Y)| ≤
      |Frame.τ (W p * Φ.matrix Ym)| + |Frame.τ (W p * coords (n p) (Y - Φ Ym))| := by
    rw [hsplit]
    exact abs_add_le _ _
  dsimp only [Y, Ym, Φ] at htri herr
  linarith

end Row7AndFrameBridge

end Paley.FreeProb.CliqueBocaFrameBridge

end
