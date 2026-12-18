/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.FreeProb.Row5SineSpaceModel
public import Paley.FreeProb.OperatorSpectralEdge
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Tactic

/-!
# Concrete Tracial Amalgamated Free Product Model for Row 5

Constructs a concrete real Banach algebra `Row5AmalgAlg` realizing the tracial amalgamated free
product of the `S₄`-invariant deterministic algebra `quartetSymModel.dom` with the commutative
Mellin algebra `MelAlg = C(Base × [-2, 2]², ℝ)` amalgamated over `B = C(Base, ℝ)`, resolving
Code §3 Steps 4–5 and discharging all operator-algebraic hypotheses of
`Row5SineSpaceModel.paleyCliqueConst_lt_c68634297_of_symAmalgModel_scaled_basis`:

* Section 1 (`SymmetricStarAndCP`): shows `quartetSymModel.dom` is closed under Hilbert adjoint,
 proves pointwise Cholesky factorization for strictly positive continuous matrix functions on
 `Base`, deduces complete positivity of `quartetMulBase` and `quartetSymModel.E`, and proves
 isometry of the GNS representation of `quartetSymModel.dom` via left-shift commutation and
 `OperatorSpectralEdge.norm_apply_le_of_power_bounds`.
* Section 2 (`MellinAlgebra`): constructs `MelAlg = C(Base × [-2, 2]², ℝ)` with fiber expectation
 `melExpect : MelAlg →L[ℝ] B`, commuting semicircle coordinates `melH0`, `melH1`, scaled average
 `melY = (β₆ / 2) • (melH0 + melH1)`, strict positivity of `quartetTau ∘ melExpect`, variance
 `β₆² / 2`, and the exact pointwise inverse Cauchy-transform centering identity on `‖g‖ < r`.
* Section 3 (`AlternatingPreHilbert`): builds the algebraic alternating-word space `AltVec` over
 `A° = ker E_A` and `S° = ker E_S` with `B`-valued inner product `bip`, proves positive
 semidefiniteness via induction on word length, constructs adjointable contractive left actions
 `lambdaA`, `lambdaS`, and constructs algebraic right actions `rhoA`, `rhoS` commuting with the
 left actions modulo `bip`-null vectors to establish traciality.
* Section 4 (`ConcreteAmalgModel`): passes to the Hilbert completion `Row5Hilbert`, builds the
 closed operator algebra `Row5AmalgAlg`, constructs the conditional expectation `row5AmalgC` by
 orthogonal compression onto the deterministic cyclic subspace `detSubspace`, and verifies all
 axioms (`hfix`, `hbimod`, `hfree_red`, `hcenter`, `htrM`).
* Section 5 (`Row5Elimination`): verifies the sanity checks `Var(Y) = β₆² / 2` and
 `6 * τ((A + P Y P)²) = (3 / 64) * ((1 - b)² + b²)`, proves `exists_tracial_row5_amalg_model`,
 and derives the self-contained Row 5 reductions without any ambient algebra parameters.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.FreeProb.Row5AmalgFreeProduct

open MeasureTheory Filter Set
open Paley.Tree Paley.Tree.Realization Paley.FreeProb Paley.FreeProb.Row5SineSpaceModel
open Paley.FreeProb.AmalgamatedCentering
open scoped RealInnerProductSpace Topology

local notation "B" => ContinuousMap Base ℝ
local notation "A" => quartetSymModel.dom
local notation "β₆" => (Quartet.qParamBeta : ℝ)
local notation "Op" => TreeH →L[ℝ] TreeH
local notation "QOp" => QuartetH →L[ℝ] QuartetH
local notation "Ω₀" => Paley.Tree.Realization.Ω

/-! ## Section 1: Adjoint closure, complete positivity, and faithful GNS norm on `A` -/

section SymmetricStarAndCP

lemma inner_quartetIn_left (i : Fin 6) (x : TreeH) (y : QuartetH) :
    ⟪quartetIn i x, y⟫ = ⟪x, y i⟫ :=
  lp.inner_single_left (𝕜 := ℝ) (G := fun _ : Fin 6 => TreeH) i x y

lemma symOp_iff_adjoint_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (T : H →L[ℝ] H) :
    SymOp T ↔ T.adjoint = T := by
  constructor
  · intro h
    refine ContinuousLinearMap.ext fun x => ext_inner_left ℝ fun y => ?_
    rw [ContinuousLinearMap.adjoint_inner_right, h]
  · intro h x y
    rw [← ContinuousLinearMap.adjoint_inner_left, h]

lemma reducedTreeAlg_adjoint_mem {T : Op} (hT : T ∈ reducedTreeAlg) :
    T.adjoint ∈ reducedTreeAlg := by
  let S_adj : Subalgebra ℝ Op :=
    { carrier := {U : Op | U.adjoint ∈ reducedTreeAlg}
      mul_mem' := fun {U V} hU hV => by
        change (U * V).adjoint ∈ reducedTreeAlg
        rw [show (U * V).adjoint = V.adjoint * U.adjoint from
          ContinuousLinearMap.adjoint_comp U V]
        exact reducedTreeAlg.mul_mem hV hU
      one_mem' := by
        change (1 : Op).adjoint ∈ reducedTreeAlg
        rw [show (1 : Op).adjoint = 1 from ContinuousLinearMap.adjoint_id]
        exact reducedTreeAlg.one_mem
      add_mem' := fun {U V} hU hV => by
        change (U + V).adjoint ∈ reducedTreeAlg
        rw [map_add]
        exact reducedTreeAlg.add_mem hU hV
      zero_mem' := by
        change (0 : Op).adjoint ∈ reducedTreeAlg
        rw [map_zero]
        exact reducedTreeAlg.zero_mem
      algebraMap_mem' := fun r => by
        change (algebraMap ℝ Op r).adjoint ∈ reducedTreeAlg
        rw [Algebra.algebraMap_eq_smul_one, map_smul,
          show (1 : Op).adjoint = 1 from ContinuousLinearMap.adjoint_id]
        exact reducedTreeAlg.smul_mem reducedTreeAlg.one_mem r }
  have hcl : IsClosed (S_adj : Set Op) :=
    (Subalgebra.isClosed_topologicalClosure _).preimage
      ContinuousLinearMap.adjoint.continuous
  have hsub : Algebra.adjoin ℝ (Set.range S) ≤ S_adj := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨c, rfl⟩
    change (S c).adjoint ∈ reducedTreeAlg
    rw [(symOp_iff_adjoint_eq (S c)).mp (S_symm c)]
    exact S_mem_reduced c
  exact closure_minimal hsub hcl hT

lemma quartetBlock_adjoint (i j : Fin 6) (T : QOp) :
    quartetBlock i j T.adjoint = (quartetBlock j i T).adjoint := by
  refine ContinuousLinearMap.ext fun x => ext_inner_left ℝ fun y => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, quartetBlock_apply, quartetBlock_apply]
  have h1 : ⟪y, T.adjoint (quartetIn j x) i⟫ = ⟪quartetIn i y, T.adjoint (quartetIn j x)⟫ := by
    exact (lp.inner_single_left (𝕜 := ℝ) (G := fun _ : Fin 6 => TreeH) i y _).symm
  have h2 : ⟪T (quartetIn i y) j, x⟫ = ⟪T (quartetIn i y), quartetIn j x⟫ :=
    (lp.inner_single_right (𝕜 := ℝ) (G := fun _ : Fin 6 => TreeH) j x _).symm
  rw [h1, ContinuousLinearMap.adjoint_inner_right, h2]

lemma quartetDom_adjoint_mem {T : QOp} (hT : T ∈ quartetDom) :
    T.adjoint ∈ quartetDom := fun i j => by
  rw [quartetBlock_adjoint]
  exact reducedTreeAlg_adjoint_mem (hT j i)

lemma quartetAction_adjoint (π : Equiv.Perm (Fin 4)) :
    (quartetAction π).adjoint = quartetAction π.symm := by
  refine ContinuousLinearMap.ext fun x => ext_inner_left ℝ fun y => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, lp.inner_eq_tsum, lp.inner_eq_tsum,
    tsum_fintype, tsum_fintype]
  simp_rw [quartetAction_apply]
  have hre : ∀ i : Fin 6,
      ⟪permute (quartetRelabel π) (y (quartetEdgePerm π i)), x i⟫ =
        ⟪y (quartetEdgePerm π i), permute (quartetRelabel π.symm) (x i)⟫ := fun i => by
    have hinv : permute (quartetRelabel π) * permute (quartetRelabel π.symm) = 1 := by
      refine ContinuousLinearMap.ext fun z => lp.ext <| funext fun w => ?_
      change permute (quartetRelabel π) (permute (quartetRelabel π.symm) z) w = z w
      rw [permute_apply, permute_apply]
      exact congrArg (fun v => (z : FreeFourInv → ℝ) v) ((quartetRelabel π).symm_apply_apply w)
    rw [← permute_inner (quartetRelabel π) (y (quartetEdgePerm π i))
      (permute (quartetRelabel π.symm) (x i))]
    change _ = ⟪_, (permute (quartetRelabel π) * permute (quartetRelabel π.symm)) (x i)⟫
    rw [hinv, one_apply_eq_self]
  simp_rw [hre]
  refine Fintype.sum_equiv (quartetEdgePerm π) _ _ fun i => ?_
  have hcancel : quartetEdgePerm π.symm (quartetEdgePerm π i) = i :=
    quartetReindexEdge_inverse π i
  rw [hcancel]

theorem quartetSymDom_adjoint_mem {T : QOp} (hT : T ∈ quartetSymDom) :
    T.adjoint ∈ quartetSymDom := by
  refine ⟨quartetDom_adjoint_mem hT.1, ?_⟩
  rintro _ ⟨π, rfl⟩
  have hcomm : quartetAction π.symm * T = T * quartetAction π.symm :=
    hT.2 _ (Set.mem_range_self π.symm)
  have hadj := congrArg ContinuousLinearMap.adjoint hcomm
  rw [show (quartetAction π.symm * T).adjoint = T.adjoint * (quartetAction π.symm).adjoint from
      ContinuousLinearMap.adjoint_comp _ _,
    show (T * quartetAction π.symm).adjoint = (quartetAction π.symm).adjoint * T.adjoint from
      ContinuousLinearMap.adjoint_comp _ _,
    quartetAction_adjoint π.symm, Equiv.symm_symm] at hadj
  exact hadj.symm

/-- Adjoint involution on the symmetric deterministic algebra `quartetSymModel.dom`. -/
def symAdj (a : A) : A := ⟨a.val.adjoint, quartetSymDom_adjoint_mem a.property⟩

@[simp] theorem symAdj_val (a : A) : (symAdj a).val = a.val.adjoint := rfl

@[simp] theorem symAdj_one : symAdj 1 = 1 :=
  Subtype.ext ContinuousLinearMap.adjoint_id

@[simp] theorem symAdj_zero : symAdj 0 = 0 :=
  Subtype.ext (map_zero ContinuousLinearMap.adjoint)

@[simp] theorem symAdj_add (a b : A) : symAdj (a + b) = symAdj a + symAdj b :=
  Subtype.ext (map_add ContinuousLinearMap.adjoint a.val b.val)

@[simp] theorem symAdj_sub (a b : A) : symAdj (a - b) = symAdj a - symAdj b :=
  Subtype.ext (map_sub ContinuousLinearMap.adjoint a.val b.val)

@[simp] theorem symAdj_smul (r : ℝ) (a : A) : symAdj (r • a) = r • symAdj a :=
  Subtype.ext (map_smul ContinuousLinearMap.adjoint r a.val)

@[simp] theorem symAdj_mul (a b : A) : symAdj (a * b) = symAdj b * symAdj a :=
  Subtype.ext (ContinuousLinearMap.adjoint_comp a.val b.val)

@[simp] theorem symAdj_symAdj (a : A) : symAdj (symAdj a) = a :=
  Subtype.ext (ContinuousLinearMap.adjoint_adjoint a.val)

@[simp] theorem symAdj_baseEmbed (u : B) :
    symAdj (baseEmbed quartetSymModel u) = baseEmbed quartetSymModel u :=
  Subtype.ext ((symOp_iff_adjoint_eq (quartetMulBase u)).mp (quartetMulBase_symm u))

theorem quartetSymE_symAdj (a : A) :
    quartetSymModel.E (symAdj a) = quartetSymModel.E a := by
  change spineExpect (block00 (quartetSymIncl (symAdj a))) =
    spineExpect (block00 (quartetSymIncl a))
  refine spineExpect_eq _ fun u v => ?_
  have h00 : (block00 (quartetSymIncl (symAdj a))).val =
      (block00 (quartetSymIncl a)).val.adjoint := quartetBlock_adjoint 0 0 a.val
  rw [h00, ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
  have hf := spineExpect_form (block00 (quartetSymIncl a)) v u
  rw [hf]
  congr 1
  ring

lemma quartetTau_mul_eq_inner (u g v : B) :
    quartetTau (u * g * v) =
      ⟪pairFuncCalc 0 1 (by decide) u Ω₀,
        pairFuncCalc 0 1 (by decide) g (pairFuncCalc 0 1 (by decide) v Ω₀)⟫ := by
  change ⟪Ω₀, pairFuncCalc 0 1 (by decide) (u * g * v) Ω₀⟫ = _
  rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, pairFuncCalc_symm]

/-- Positivity detection on `B = C(Base, ℝ)` from quadratic forms under `quartetTau`, derived
directly from the public `pairFuncCalc_cyclic_bound`. -/
theorem quartetTau_detect (g : B) (h : ∀ v : B, 0 ≤ quartetTau (v * g * v)) :
    ∀ s : Base, 0 ≤ g s := by
  let negP : B := ⟨fun s => max (-g s) 0, by fun_prop⟩
  have hneg_nn : ∀ s, 0 ≤ negP s := fun s => le_max_right _ _
  have hcube_eq : negP * g * negP = -(negP * negP * negP) := by
    ext s
    change max (-g s) 0 * g s * max (-g s) 0 = -(max (-g s) 0 * max (-g s) 0 * max (-g s) 0)
    rcases le_total (g s) 0 with hs | hs
    · rw [max_eq_left (neg_nonneg.mpr hs)]; ring
    · rw [max_eq_right (neg_nonpos.mpr hs)]; ring
  let w : B := ⟨fun s => Real.sqrt ((negP s) ^ 3), by fun_prop⟩
  have hw_sq : w * w = negP * negP * negP := by
    ext s
    change Real.sqrt ((negP s) ^ 3) * Real.sqrt ((negP s) ^ 3) = negP s * negP s * negP s
    rw [Real.mul_self_sqrt (pow_nonneg (hneg_nn s) 3)]
    ring
  have hw_zero : ∀ v : B, ‖pairFuncCalc 0 1 (by decide) w (pairFuncCalc 0 1 (by decide) v Ω₀)‖ ≤
      0 * ‖pairFuncCalc 0 1 (by decide) v Ω₀‖ := fun v => by
    rw [zero_mul]
    have hsq : ‖pairFuncCalc 0 1 (by decide) w (pairFuncCalc 0 1 (by decide) v Ω₀)‖ ^ 2 =
        quartetTau (v * (negP * negP * negP) * v) := by
      rw [← real_inner_self_eq_norm_sq, pairFuncCalc_symm, ← mul_apply_eq_comp, ← map_mul,
        hw_sq, quartetTau_mul_eq_inner]
    have hle : quartetTau (v * (negP * negP * negP) * v) ≤ 0 := by
      have h1 := h (v * negP)
      have heq : (v * negP) * g * (v * negP) = -(v * (negP * negP * negP) * v) := by
        calc (v * negP) * g * (v * negP) = v * (negP * g * negP) * v := by ring
          _ = v * (-(negP * negP * negP)) * v := by rw [hcube_eq]
          _ = -(v * (negP * negP * negP) * v) := by ring
      rw [heq, map_neg] at h1
      linarith
    have hge : 0 ≤ ‖pairFuncCalc 0 1 (by decide) w (pairFuncCalc 0 1 (by decide) v Ω₀)‖ ^ 2 :=
      sq_nonneg _
    have h0 : ‖pairFuncCalc 0 1 (by decide) w (pairFuncCalc 0 1 (by decide) v Ω₀)‖ ^ 2 = 0 :=
      le_antisymm (hsq.le.trans hle) hge
    exact (sq_eq_zero_iff.mp h0).le
  have hwnorm : ‖w‖ ≤ 0 := (pairFuncCalc_cyclic_bound w le_rfl).mpr hw_zero
  intro s
  have hw0 : w s = 0 := by
    have := (w.norm_coe_le_norm s).trans hwnorm
    exact norm_le_zero_iff.mp this
  have hcub0 : (negP s) ^ 3 = 0 := by
    have hsq := congrArg (fun t => t * t) hw0
    change Real.sqrt ((negP s) ^ 3) * Real.sqrt ((negP s) ^ 3) = 0 * 0 at hsq
    rwa [Real.mul_self_sqrt (pow_nonneg (hneg_nn s) 3), mul_zero] at hsq
  have hneg0 : negP s = 0 := pow_eq_zero_iff (n := 3) (by norm_num) |>.mp hcub0
  have hle0 : -g s ≤ 0 := (le_max_left (-g s) 0).trans hneg0.le
  linarith

/-- Strict positivity of `quartetTau` on nonzero nonnegative functions in `B = C(Base, ℝ)`. -/
theorem quartetTau_pos_of_nonneg_of_pos (u : B) (hu : ∀ s, 0 ≤ u s) {s₀ : Base}
    (hs₀ : 0 < u s₀) : 0 < quartetTau u := by
  have hnn : 0 ≤ quartetTau u := quartetTau_pos u hu
  refine lt_of_le_of_ne hnn ?_
  intro hzero
  have h0 : ∀ v : B, 0 ≤ quartetTau (v * (-u) * v) := fun v => by
    have hbound : ∀ s, (v * u * v) s ≤ ‖v‖ ^ 2 * u s := fun s => by
      change v s * u s * v s ≤ ‖v‖ ^ 2 * u s
      have hv : v s * v s ≤ ‖v‖ ^ 2 := by
        rw [← sq, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (by simpa [Real.norm_eq_abs] using v.norm_coe_le_norm s) 2
      have hmul := mul_le_mul_of_nonneg_right hv (hu s)
      linarith
    have hle : quartetTau (v * u * v) ≤ ‖v‖ ^ 2 * quartetTau u := by
      have hsub : 0 ≤ quartetTau (‖v‖ ^ 2 • u - v * u * v) :=
        quartetTau_pos _ fun s => sub_nonneg.mpr (hbound s)
      rw [map_sub, map_smul, smul_eq_mul] at hsub
      linarith
    have hge : 0 ≤ quartetTau (v * u * v) :=
      quartetTau_pos _ fun s => by
        change 0 ≤ v s * u s * v s
        have : v s * u s * v s = (v s) ^ 2 * u s := by ring
        rw [this]
        exact mul_nonneg (sq_nonneg _) (hu s)
    rw [← hzero, mul_zero] at hle
    have heq : quartetTau (v * u * v) = 0 := le_antisymm hle hge
    rw [show v * (-u) * v = -(v * u * v) by ring, map_neg, heq, neg_zero]
  have hle0 := quartetTau_detect (-u) h0 s₀
  change 0 ≤ -u s₀ at hle0
  linarith

/-- Pointwise positive semidefinite symmetric matrix of functions in `B = C(Base, ℝ)`. -/
def BMatrixPos (N : ℕ) (M : Fin N → Fin N → B) : Prop :=
  (∀ i j, M i j = M j i) ∧ ∀ (s : Base) (c : Fin N → ℝ), 0 ≤ ∑ i, ∑ j, c i * M i j s * c j

/-- Pointwise strictly positive definite symmetric matrix of functions in `B = C(Base, ℝ)`. -/
def BMatrixPosDef (N : ℕ) (M : Fin N → Fin N → B) : Prop :=
  (∀ i j, M i j = M j i) ∧
    ∀ (s : Base) (c : Fin N → ℝ), (∃ i, c i ≠ 0) → 0 < ∑ i, ∑ j, c i * M i j s * c j

lemma exists_cholesky_of_posDef :
    ∀ (N : ℕ) (M : Fin N → Fin N → B), BMatrixPosDef N M →
      ∃ L : Fin N → Fin N → B, ∀ i j, M i j = ∑ r, L i r * L j r
  | 0, _, _ => ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | N + 1, M, hM => by
    have h00 : ∀ s : Base, 0 < M 0 0 s := fun s => by
      have h := hM.2 s (fun i => if i = 0 then 1 else 0) ⟨0, by simp⟩
      have hsum : (∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
          (if i = 0 then (1 : ℝ) else 0) * M i j s * (if j = 0 then 1 else 0)) = M 0 0 s := by
        rw [Finset.sum_eq_single (0 : Fin (N + 1))]
        · rw [Finset.sum_eq_single (0 : Fin (N + 1))]
          · simp
          · intro j _ hj; simp [hj]
          · intro h; exact absurd (Finset.mem_univ 0) h
        · intro i _ hi; simp [hi]
        · intro h; exact absurd (Finset.mem_univ 0) h
      rwa [hsum] at h
    let v : Fin (N + 1) → B := fun i =>
      ⟨fun s => M i 0 s / Real.sqrt (M 0 0 s),
        (M i 0).continuous.div (Real.continuous_sqrt.comp (M 0 0).continuous)
          fun s => (Real.sqrt_pos.mpr (h00 s)).ne'⟩
    have hv0 : ∀ i : Fin (N + 1), v 0 * v i = M 0 i := fun i => by
      ext s
      change (M 0 0 s / Real.sqrt (M 0 0 s)) * (M i 0 s / Real.sqrt (M 0 0 s)) = M 0 i s
      have hpos := h00 s
      rw [div_mul_div_comm, Real.mul_self_sqrt hpos.le, mul_div_cancel_left₀ _ hpos.ne',
        hM.1 i 0]
    have hvi0 : ∀ i : Fin (N + 1), v i * v 0 = M i 0 := fun i => by
      rw [mul_comm, hv0 i, hM.1 0 i]
    let M' : Fin N → Fin N → B := fun i j => M i.succ j.succ - v i.succ * v j.succ
    have hM' : BMatrixPosDef N M' := by
      refine ⟨fun i j => by dsimp only [M']; rw [hM.1 i.succ j.succ, mul_comm (v i.succ)], ?_⟩
      intro s c ⟨k, hk⟩
      let S : ℝ := ∑ i : Fin N, c i * M i.succ 0 s
      let a : ℝ := M 0 0 s
      have ha : 0 < a := h00 s
      let d₀ : ℝ := -S / a
      let d : Fin (N + 1) → ℝ := Fin.cons d₀ c
      have hd_pos : 0 < ∑ i : Fin (N + 1), ∑ j : Fin (N + 1), d i * M i j s * d j :=
        hM.2 s d ⟨k.succ, by simpa [d] using hk⟩
      have hcross1 : ∑ j : Fin N, d₀ * M 0 j.succ s * c j = d₀ * S := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hM.1 0 j.succ]
        ring
      have hcross2 : ∑ i : Fin N, c i * M i.succ 0 s * d₀ = S * d₀ := by
        rw [← Finset.sum_mul]
      have hfull : (∑ i : Fin (N + 1), ∑ j : Fin (N + 1), d i * M i j s * d j) =
          (∑ i : Fin N, ∑ j : Fin N, c i * M i.succ j.succ s * c j) - S ^ 2 / a := by
        rw [Fin.sum_univ_succ]
        simp_rw [Fin.sum_univ_succ, d, Fin.cons_zero, Fin.cons_succ]
        rw [Finset.sum_add_distrib, hcross1, hcross2]
        have hcalc : d₀ * a * d₀ + d₀ * S + S * d₀ = -(S ^ 2 / a) := by
          dsimp only [d₀]
          field_simp [ha.ne']
          ring
        change d₀ * a * d₀ + d₀ * S + (S * d₀ + _) = _
        linarith
      have hvsum : (∑ i : Fin N, ∑ j : Fin N, c i * (v i.succ s * v j.succ s) * c j) =
          S ^ 2 / a := by
        have hfac : ∀ i j : Fin N, c i * (v i.succ s * v j.succ s) * c j =
            (c i * M i.succ 0 s) * (c j * M j.succ 0 s) / a := fun i j => by
          change c i * ((M i.succ 0 s / Real.sqrt a) * (M j.succ 0 s / Real.sqrt a)) * c j = _
          rw [div_mul_div_comm, Real.mul_self_sqrt ha.le]
          ring
        simp_rw [hfac, ← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_mul, ← sq]
        rfl
      have hdiff : (∑ i : Fin N, ∑ j : Fin N, c i * M' i j s * c j) =
          (∑ i : Fin N, ∑ j : Fin N, c i * M i.succ j.succ s * c j) -
            (∑ i : Fin N, ∑ j : Fin N, c i * (v i.succ s * v j.succ s) * c j) := by
        simp_rw [M', FunLike.coe_sub, Pi.sub_apply, FunLike.coe_mul, Pi.mul_apply,
          mul_sub, sub_mul, Finset.sum_sub_distrib]
      rw [hdiff, hvsum, ← hfull]
      exact hd_pos
    obtain ⟨L', hL'⟩ := exists_cholesky_of_posDef N M' hM'
    let L : Fin (N + 1) → Fin (N + 1) → B := fun i r =>
      Fin.cases (v i) (fun r' => Fin.cases 0 (fun i' => L' i' r') i) r
    refine ⟨L, fun i j => ?_⟩
    rw [Fin.sum_univ_succ]
    refine Fin.cases ?_ (fun i' => ?_) i
    · refine Fin.cases ?_ (fun j' => ?_) j
      · simp [L, hv0 0]
      · simp [L, hv0 j'.succ]
    · refine Fin.cases ?_ (fun j' => ?_) j
      · simp [L, hvi0 i'.succ]
      · simp only [L, Fin.cases_zero, Fin.cases_succ, ← hL' i' j', M']
        ring

/-- Complete positivity of `quartetMulBase : B →ₐ[ℝ] (QuartetH →L[ℝ] QuartetH)`. -/
theorem quartetMulBase_cp {N : ℕ} {M : Fin N → Fin N → B} (hM : BMatrixPos N M)
    (ξ : Fin N → QuartetH) :
    0 ≤ ∑ i, ∑ j, ⟪ξ i, quartetMulBase (M i j) (ξ j)⟫ := by
  let S : ℝ := ∑ i, ∑ j, ⟪ξ i, quartetMulBase (M i j) (ξ j)⟫
  let C : ℝ := ∑ i, ⟪ξ i, ξ i⟫
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ => real_inner_self_nonneg
  have hε : ∀ ε : ℝ, 0 < ε → 0 ≤ S + ε * C := fun ε hε_pos => by
    let Mε : Fin N → Fin N → B := fun i j => M i j + if i = j then ε • (1 : B) else 0
    have hMε : BMatrixPosDef N Mε := by
      refine ⟨fun i j => by
        dsimp only [Mε]
        rw [hM.1 i j]
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij, Ne.symm hij], ?_⟩
      intro s c ⟨k, hk⟩
      have hsplit : (∑ i : Fin N, ∑ j : Fin N, c i * Mε i j s * c j) =
          (∑ i : Fin N, ∑ j : Fin N, c i * M i j s * c j) + ε * ∑ i : Fin N, c i ^ 2 := by
        have hterm : ∀ i j : Fin N, c i * Mε i j s * c j =
            c i * M i j s * c j + if i = j then ε * c i ^ 2 else 0 := fun i j => by
          dsimp only [Mε]
          by_cases hij : i = j
          · subst hij
            simp only [↓reduceIte, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul,
              Pi.smul_apply, FunLike.coe_one, Pi.one_apply, smul_eq_mul, mul_one]
            ring
          · simp [hij]
        simp_rw [hterm, Finset.sum_add_distrib]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [Ne.symm hji]
        · intro h; exact absurd (Finset.mem_univ i) h
      have hck : 0 < c k ^ 2 := sq_pos_of_ne_zero hk
      have hsq : c k ^ 2 ≤ ∑ i : Fin N, c i ^ 2 :=
        Finset.single_le_sum (f := fun i => c i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
      rw [hsplit]
      linarith [hM.2 s c, mul_pos hε_pos (lt_of_lt_of_le hck hsq)]
    obtain ⟨L, hL⟩ := exists_cholesky_of_posDef N Mε hMε
    have hpos : 0 ≤ ∑ i, ∑ j, ⟪ξ i, quartetMulBase (Mε i j) (ξ j)⟫ := by
      have hrew : (∑ i, ∑ j, ⟪ξ i, quartetMulBase (Mε i j) (ξ j)⟫) =
          ∑ r : Fin N, ⟪∑ i : Fin N, quartetMulBase (L i r) (ξ i),
            ∑ j : Fin N, quartetMulBase (L j r) (ξ j)⟫ := by
        have hterm : ∀ i j, ⟪ξ i, quartetMulBase (Mε i j) (ξ j)⟫ =
            ∑ r, ⟪quartetMulBase (L i r) (ξ i), quartetMulBase (L j r) (ξ j)⟫ := fun i j => by
          rw [hL, map_sum, _root_.sum_apply, inner_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [map_mul, mul_apply_eq_comp, ← quartetMulBase_symm (L i r)]
        simp_rw [hterm]
        simp_rw [sum_inner]
        simp_rw [inner_sum]
        exact (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans Finset.sum_comm
      rw [hrew]
      exact Finset.sum_nonneg fun r _ => real_inner_self_nonneg
    have hval : (∑ i, ∑ j, ⟪ξ i, quartetMulBase (Mε i j) (ξ j)⟫) = S + ε * C := by
      have hterm : ∀ i j : Fin N, ⟪ξ i, quartetMulBase (Mε i j) (ξ j)⟫ =
          ⟪ξ i, quartetMulBase (M i j) (ξ j)⟫ + if i = j then ε * ⟪ξ i, ξ i⟫ else 0 :=
        fun i j => by
          dsimp only [Mε]
          by_cases hij : i = j
          · subst hij
            simp [map_add, map_smul, map_one, inner_add_right, real_inner_smul_right]
          · simp [hij]
      simp_rw [hterm, Finset.sum_add_distrib]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Ne.symm hji]
      · intro h; exact absurd (Finset.mem_univ i) h
    linarith
  by_contra! hS
  let ε : ℝ := -S / (2 * (C + 1))
  have hε_pos : 0 < ε := div_pos (by linarith) (by positivity)
  have h1 := hε ε hε_pos
  have h2 : ε * C ≤ -S / 2 := by
    dsimp only [ε]
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  linarith

lemma quartetTau_E_sandwich (X a b : A) (u w : B) :
    quartetTau (u * quartetSymModel.E (symAdj a * X * b) * w) =
      ⟪a.val (quartetIn 0 (pairFuncCalc 0 1 (by decide) u Ω₀)),
        X.val (b.val (quartetIn 0 (pairFuncCalc 0 1 (by decide) w Ω₀)))⟫ := by
  have hsf := spineExpect_form (block00 (quartetSymIncl (symAdj a * X * b))) u w
  change quartetTau (u * spineExpect (block00 (quartetSymIncl (symAdj a * X * b))) * w) = _
  rw [← hsf]
  change ⟪pairFuncCalc 0 1 (by decide) u Ω₀,
    ((a.val.adjoint * X.val * b.val) (quartetIn 0 (pairFuncCalc 0 1 (by decide) w Ω₀))) 0⟫ = _
  rw [← lp.inner_single_left (𝕜 := ℝ) (G := fun _ : Fin 6 => TreeH)]
  change ⟪quartetIn 0 (pairFuncCalc 0 1 (by decide) u Ω₀),
    (a.val.adjoint * (X.val * b.val)) (quartetIn 0 (pairFuncCalc 0 1 (by decide) w Ω₀))⟫ = _
  rw [mul_apply_eq_comp, mul_apply_eq_comp, ContinuousLinearMap.adjoint_inner_right]

lemma quartetTau_smul_sandwich (r₁ r₂ : ℝ) (v e : B) :
    quartetTau (v * ((r₁ * r₂) • e) * v) = quartetTau ((r₁ • v) * e * (r₂ • v)) := by
  congr 1
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm r₂ r₁]

/-- Complete positivity of `quartetSymModel.E` twisted by any `B`-matrix `M`. -/
theorem quartetSymE_cp {N : ℕ} {M : Fin N → Fin N → B} (hM : BMatrixPos N M)
    (a : Fin N → A) :
    BMatrixPos N (fun i j =>
      quartetSymModel.E (symAdj (a i) * baseEmbed quartetSymModel (M i j) * a j)) := by
  refine ⟨fun i j => ?_, fun s c => ?_⟩
  · dsimp only
    rw [← quartetSymE_symAdj, symAdj_mul, symAdj_mul, symAdj_symAdj, symAdj_baseEmbed,
      hM.1 i j, mul_assoc]
  · let g : B := ∑ i, ∑ j, (c i * c j) •
      quartetSymModel.E (symAdj (a i) * baseEmbed quartetSymModel (M i j) * a j)
    have hg_apply : g s = ∑ i, ∑ j, c i *
        quartetSymModel.E (symAdj (a i) * baseEmbed quartetSymModel (M i j) * a j) s * c j := by
      simp only [g, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
        Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [← hg_apply]
    refine quartetTau_detect g (fun v => ?_) s
    let ξ : Fin N → QuartetH := fun i =>
      (a i).val (quartetIn 0 (pairFuncCalc 0 1 (by decide) (c i • v) Ω₀))
    have hrew : quartetTau (v * g * v) =
        ∑ i, ∑ j, ⟪ξ i, quartetMulBase (M i j) (ξ j)⟫ := by
      simp only [g, Finset.mul_sum, Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [quartetTau_smul_sandwich]
      exact quartetTau_E_sandwich _ _ _ _ _
    rw [hrew]
    exact quartetMulBase_cp hM ξ

/-- Complete positivity of `quartetSymModel.E` twisted by any positive symmetric operator
`T : A`. -/
theorem quartetSymE_posOp_cp {N : ℕ} {T : A} (hT_sym : symAdj T = T) (hT : PosOp T.val)
    (a : Fin N → A) :
    BMatrixPos N (fun i j => quartetSymModel.E (symAdj (a i) * T * a j)) := by
  refine ⟨fun i j => ?_, fun s c => ?_⟩
  · dsimp only
    rw [← quartetSymE_symAdj, symAdj_mul, symAdj_mul, symAdj_symAdj, hT_sym, mul_assoc]
  · let g : B := ∑ i, ∑ j, (c i * c j) • quartetSymModel.E (symAdj (a i) * T * a j)
    have hg_apply : g s = ∑ i, ∑ j,
        c i * quartetSymModel.E (symAdj (a i) * T * a j) s * c j := by
      simp only [g, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
        Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [← hg_apply]
    refine quartetTau_detect g (fun v => ?_) s
    let ξ : Fin N → QuartetH := fun i =>
      (a i).val (quartetIn 0 (pairFuncCalc 0 1 (by decide) (c i • v) Ω₀))
    have hrew : quartetTau (v * g * v) = ⟪∑ i, ξ i, T.val (∑ j, ξ j)⟫ := by
      simp only [g, Finset.mul_sum, Finset.sum_mul, map_sum]
      rw [sum_inner]
      simp only [inner_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [quartetTau_smul_sandwich]
      exact quartetTau_E_sandwich _ _ _ _ _
    rw [hrew]
    exact hT _

/-- Left-multiplication operator on `TreeH` for a list of generators. -/
def leftMulListOp : List (Fin 4) → Op
  | [] => 1
  | c :: l => permute (letter true c) * leftMulListOp l

lemma leftMulListOp_inner (l : List (Fin 4)) (x y : TreeH) :
    ⟪leftMulListOp l x, leftMulListOp l y⟫ = ⟪x, y⟫ := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    change ⟪permute (letter true c) (leftMulListOp l x),
      permute (letter true c) (leftMulListOp l y)⟫ = _
    rw [permute_inner, ih]

lemma permute_letter_treeBasis (c : Fin 4) (u : FreeFourInv) :
    permute (letter true c) (treeBasis u) = treeBasis (leftMul c u) := by
  refine lp.ext <| funext fun v => ?_
  rw [permute_apply, ← treeBasis_inner, ← treeBasis_inner v,
    orthonormal_iff_ite.mp treeBasis.orthonormal, orthonormal_iff_ite.mp treeBasis.orthonormal]
  have heq : letter true c v = u ↔ v = leftMul c u := by
    change leftMul c v = u ↔ v = leftMul c u
    constructor
    · intro h; rw [← h, leftMul_invol]
    · intro h; rw [h, leftMul_invol]
  simp only [heq]

lemma leftMulListOp_omega (w : FreeFourInv) :
    leftMulListOp w.val Ω₀ = treeBasis w := by
  rcases w with ⟨l, hl⟩
  induction l with
  | nil => rfl
  | cons c t ih =>
    have ht : isReduced t = true := isReduced_tail hl
    have hstep : leftMul c ⟨t, ht⟩ = ⟨c :: t, hl⟩ := by
      cases t with
      | nil => apply Subtype.ext; rfl
      | cons a s =>
        have hne : a ≠ c := by
          simp only [isReduced, Bool.and_eq_true, decide_eq_true_eq] at hl
          exact Ne.symm hl.1
        apply Subtype.ext
        simp [leftMul, hne]
    change permute (letter true c) (leftMulListOp t Ω₀) = treeBasis ⟨c :: t, hl⟩
    rw [ih ht]
    exact (permute_letter_treeBasis c ⟨t, ht⟩).trans (congrArg treeBasis hstep)

lemma leftMulListOp_comm_reduced (l : List (Fin 4)) {T : Op} (hT : T ∈ reducedTreeAlg) :
    leftMulListOp l * T = T * leftMulListOp l := by
  induction l with
  | nil => simp [leftMulListOp]
  | cons c l ih =>
    have hc : permute (letter true c) * T = T * permute (letter true c) := by
      have hcent : permute (letter true c) ∈ Subalgebra.centralizer ℝ (Set.range S) := by
        rintro _ ⟨d, rfl⟩
        refine ContinuousLinearMap.ext fun x => lp.ext <| funext fun w => ?_
        rw [mul_apply_eq_comp, mul_apply_eq_comp, S_apply, genOp, permute_apply, permute_apply,
          S_apply, genOp]
        change x (leftMul c (rightMul w d)) = x (rightMul (leftMul c w) d)
        exact congrArg x (leftMul_rightMul_comm c d w)
      exact Subalgebra.topologicalClosure_adjoin_le_centralizer_centralizer ℝ (Set.range S)
        hT _ hcent
    change (permute (letter true c) * leftMulListOp l) * T =
      T * (permute (letter true c) * leftMulListOp l)
    rw [mul_assoc, ih, ← mul_assoc, hc, mul_assoc]

/-- Block-diagonal left-shift operator on `QuartetH` commuting with every operator in
`quartetDom`. -/
def quartetLeftShift (l : List (Fin 4)) : QOp :=
  amplify (Fin 6) (leftMulListOp l)

lemma quartetLeftShift_inner (l : List (Fin 4)) (x y : QuartetH) :
    ⟪quartetLeftShift l x, quartetLeftShift l y⟫ = ⟪x, y⟫ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  exact tsum_congr fun i => leftMulListOp_inner l (x i) (y i)

lemma quartetLeftShift_in (l : List (Fin 4)) (i : Fin 6) (x : TreeH) :
    quartetLeftShift l (quartetIn i x) = quartetIn i (leftMulListOp l x) := by
  refine lp.ext <| funext fun j => ?_
  change leftMulListOp l (quartetIn i x j) = quartetIn i (leftMulListOp l x) j
  by_cases h : j = i
  · subst h; simp [quartetIn]
  · simp [quartetIn, h]

lemma quartetLeftShift_comm_dom (l : List (Fin 4)) {T : QOp} (hT : T ∈ quartetDom) :
    quartetLeftShift l * T = T * quartetLeftShift l := by
  refine ContinuousLinearMap.ext fun x => lp.ext <| funext fun i => ?_
  have hx : ∑ j : Fin 6, quartetIn j (x j) = x :=
    (hasSum_fintype _).unique (lp.hasSum_single (by simp) x)
  have hstep : ∀ j : Fin 6,
      (quartetLeftShift l * T) (quartetIn j (x j)) i =
        (T * quartetLeftShift l) (quartetIn j (x j)) i := fun j => by
    rw [mul_apply_eq_comp, mul_apply_eq_comp, quartetLeftShift_in]
    change leftMulListOp l (quartetBlock i j T (x j)) = quartetBlock i j T (leftMulListOp l (x j))
    exact DFunLike.congr_fun (leftMulListOp_comm_reduced l (hT i j)) (x j)
  calc (quartetLeftShift l * T) x i
      = (quartetLeftShift l * T) (∑ j : Fin 6, quartetIn j (x j)) i := by rw [hx]
    _ = ∑ j : Fin 6, (quartetLeftShift l * T) (quartetIn j (x j)) i := by
        rw [map_sum, lp.coeFn_sum, Finset.sum_apply]
    _ = ∑ j : Fin 6, (T * quartetLeftShift l) (quartetIn j (x j)) i :=
        Finset.sum_congr rfl fun j _ => hstep j
    _ = (T * quartetLeftShift l) (∑ j : Fin 6, quartetIn j (x j)) i := by
        rw [map_sum, lp.coeFn_sum, Finset.sum_apply]
    _ = (T * quartetLeftShift l) x i := by rw [hx]

/-- Faithful norm recovery on `quartetSymModel.dom`: if the trace moments of `T = a* a` grow at
most like `M^(4k)`, then `‖a‖ ≤ M`. -/
theorem norm_le_of_symTrace_pow_bound (a : A) {M : ℝ} (hM : 0 ≤ M)
    (hpow : ∀ k : ℕ,
      quartetTau (quartetSymModel.E ((symAdj a * a) ^ (2 * k))) ≤ (M ^ 2) ^ (2 * k)) :
    ‖a‖ ≤ M := by
  let T : A := symAdj a * a
  have hT_self : IsSelfAdjoint T.val := by
    change T.val.adjoint = T.val
    have hTT : symAdj T = T := by simp [T]
    exact congrArg Subtype.val hTT
  have hbasis_pow : ∀ (i : Fin 6) (w : FreeFourInv) (k : ℕ),
      ‖(T.val ^ k) (quartetIn i (treeBasis w))‖ ≤ Real.sqrt 6 * (M ^ 2) ^ k := by
    intro i w k
    have hcomm : quartetLeftShift w.val * (T.val ^ k) = (T.val ^ k) * quartetLeftShift w.val :=
      quartetLeftShift_comm_dom w.val (T ^ k).property.1
    have hnorm : ‖(T.val ^ k) (quartetIn i (treeBasis w))‖ ^ 2 =
        ⟪quartetIn i Ω₀, (T.val ^ (2 * k)) (quartetIn i Ω₀)⟫ := by
      have hvec : (T.val ^ k) (quartetIn i (treeBasis w)) =
          quartetLeftShift w.val ((T.val ^ k) (quartetIn i Ω₀)) := by
        rw [← leftMulListOp_omega w, ← quartetLeftShift_in, ← mul_apply_eq_comp, ← hcomm,
          mul_apply_eq_comp]
      rw [← real_inner_self_eq_norm_sq, hvec, quartetLeftShift_inner]
      have hadj : (T.val ^ k).adjoint = T.val ^ k := by
        rw [← ContinuousLinearMap.star_eq_adjoint, star_pow, hT_self.star_eq]
      rw [← ContinuousLinearMap.adjoint_inner_right, hadj, ← mul_apply_eq_comp, ← pow_add,
        two_mul]
    have hdiag : ⟪quartetIn i Ω₀, (T.val ^ (2 * k)) (quartetIn i Ω₀)⟫ ≤
        6 * quartetTau (quartetSymModel.E (T ^ (2 * k))) := by
      rw [← quartetSymDom_trace_eq]
      change _ ≤ 6 * (1 / 6 * ∑ j : Fin 6, treeRootState (quartetBlock j j (T ^ (2 * k)).val))
      have h6 : 6 * (1 / 6 * ∑ j : Fin 6, treeRootState (quartetBlock j j (T ^ (2 * k)).val)) =
          ∑ j : Fin 6, treeRootState (quartetBlock j j (T ^ (2 * k)).val) := by ring
      rw [h6]
      have hterm : ⟪quartetIn i Ω₀, (T.val ^ (2 * k)) (quartetIn i Ω₀)⟫ =
          treeRootState (quartetBlock i i (T ^ (2 * k)).val) := by
        change ⟪quartetIn i Ω₀, (T ^ (2 * k)).val (quartetIn i Ω₀)⟫ =
          ⟪Ω₀, (T ^ (2 * k)).val (quartetIn i Ω₀) i⟫
        exact inner_quartetIn_left i Ω₀ _
      rw [hterm]
      refine Finset.single_le_sum
        (f := fun j => treeRootState (quartetBlock j j (T ^ (2 * k)).val)) (fun j _ => ?_)
        (Finset.mem_univ i)
      have hpos : PosOp (T ^ (2 * k)).val := by
        intro x
        have heq : (T ^ (2 * k)).val = (T.val ^ k).adjoint * (T.val ^ k) := by
          have hadj : (T.val ^ k).adjoint = T.val ^ k := by
            rw [← ContinuousLinearMap.star_eq_adjoint, star_pow, hT_self.star_eq]
          rw [hadj, ← pow_add, ← two_mul]
          rfl
        rw [heq, mul_apply_eq_comp, ContinuousLinearMap.adjoint_inner_right]
        exact real_inner_self_nonneg
      have hj := hpos (quartetIn j Ω₀)
      rw [inner_quartetIn_left] at hj
      exact hj
    have hsq : ‖(T.val ^ k) (quartetIn i (treeBasis w))‖ ^ 2 ≤
        (Real.sqrt 6 * (M ^ 2) ^ k) ^ 2 := by
      rw [hnorm, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6), ← pow_mul, mul_comm k 2]
      exact hdiag.trans (mul_le_mul_of_nonneg_left (hpow k) (by norm_num))
    exact le_of_sq_le_sq hsq (by positivity)
  have hspan : ∀ x ∈ Submodule.span ℝ (Set.range (blockBasis (Fin 6) treeBasis)),
      ‖T.val x‖ ≤ M ^ 2 * ‖x‖ := by
    intro x hx
    have hex : ∃ C : ℝ, ∀ k : ℕ, ‖(T.val ^ k) x‖ ≤ C * (M ^ 2) ^ k := by
      induction hx using Submodule.span_induction with
      | mem y hy =>
        rcases hy with ⟨⟨i, w⟩, rfl⟩
        refine ⟨Real.sqrt 6, fun k => ?_⟩
        have hb : blockBasis (Fin 6) treeBasis (i, w) = quartetIn i (treeBasis w) := by
          refine lp.ext <| funext fun j => ?_
          rw [← (treeBasis.repr).injective.eq_iff]
          refine lp.ext <| funext fun u => ?_
          rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply,
            ← blockBasis_coord treeBasis _ (j, u), HilbertBasis.repr_apply_apply,
            orthonormal_iff_ite.mp (blockBasis (Fin 6) treeBasis).orthonormal]
          by_cases hji : j = i
          · subst hji
            simp only [quartetIn, lp.singleContinuousLinearMap_apply, lp.single_apply_self,
              orthonormal_iff_ite.mp treeBasis.orthonormal, Prod.mk.injEq, true_and]
          · simp [quartetIn, hji]
        rw [hb]
        exact hbasis_pow i w k
      | zero => exact ⟨0, fun k => by simp⟩
      | add y z _ _ ihy ihz =>
        rcases ihy with ⟨Cy, hCy⟩
        rcases ihz with ⟨Cz, hCz⟩
        refine ⟨Cy + Cz, fun k => ?_⟩
        rw [map_add, add_mul]
        exact (norm_add_le _ _).trans (add_le_add (hCy k) (hCz k))
      | smul r y _ ihy =>
        rcases ihy with ⟨Cy, hCy⟩
        refine ⟨|r| * Cy, fun k => ?_⟩
        rw [map_smul, norm_smul, Real.norm_eq_abs, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hCy k) (abs_nonneg r)
    obtain ⟨C, hC⟩ := hex
    exact norm_apply_le_of_power_bounds hT_self (sq_nonneg M) x C hC
  have hall : ∀ x : QuartetH, ‖T.val x‖ ≤ M ^ 2 * ‖x‖ := fun x => by
    have hdense : Dense (Submodule.span ℝ (Set.range (blockBasis (Fin 6) treeBasis)) :
        Set QuartetH) := by
      exact Submodule.dense_iff_topologicalClosure_eq_top.mpr
        (blockBasis (Fin 6) treeBasis).dense_span
    exact hdense.induction (P := fun x => ‖T.val x‖ ≤ M ^ 2 * ‖x‖) hspan
      (isClosed_le (by fun_prop) (by fun_prop)) x
  change ‖a.val‖ ≤ M
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun x => ?_
  have hsq : ‖a.val x‖ ^ 2 ≤ (M * ‖x‖) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← ContinuousLinearMap.adjoint_inner_right,
      ← mul_apply_eq_comp]
    change ⟪x, T.val x⟫ ≤ (M * ‖x‖) ^ 2
    calc ⟪x, T.val x⟫ ≤ ‖x‖ * ‖T.val x‖ := real_inner_le_norm x (T.val x)
      _ ≤ ‖x‖ * (M ^ 2 * ‖x‖) := mul_le_mul_of_nonneg_left (hall x) (norm_nonneg x)
      _ = (M * ‖x‖) ^ 2 := by ring
  exact le_of_sq_le_sq hsq (mul_nonneg hM (norm_nonneg x))

end SymmetricStarAndCP

/-! ## Section 2: Concrete commutative Mellin algebra `MelAlg = C(Base × [-2, 2]², ℝ)` -/

section MellinAlgebra

/-- Compact support `[-2, 2]` of each standard semicircle coordinate. -/
abbrev SemicircleDom := Set.Icc (-2 : ℝ) 2

/-- Fiber `[-2, 2] × [-2, 2]` carrying two commuting standard semicircular variables. -/
abbrev MellinFiber := SemicircleDom × SemicircleDom

/-- Product space `Base × [-2, 2]²` for the Mellin `B`-algebra. -/
abbrev MellinDom := Base × MellinFiber

/-- Commutative real Banach algebra `C(Base × [-2, 2]², ℝ)`. -/
abbrev MelAlg := ContinuousMap MellinDom ℝ

/-- Continuous clamping map `ℝ → [-2, 2]`. -/
def clamp2 (x : ℝ) : SemicircleDom :=
  ⟨max (-2 : ℝ) (min 2 x), le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

lemma continuous_clamp2 : Continuous clamp2 :=
  (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _

lemma clamp2_val_of_mem {x : ℝ} (hx : x ∈ Set.Icc (-2 : ℝ) 2) :
    (clamp2 x).val = x := by
  simp [clamp2, min_eq_right hx.2, max_eq_right hx.1]

lemma integral_semicircleDensity_eq_one' :
    ∫ x in (-2 : ℝ)..2, Quartet.semicircleDensity x = 1 := by
  have h := Quartet.integral_semicircle_pow_even 0
  simpa [Quartet.catalan_zero] using h

lemma semicircleDensity_pos_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (-2 : ℝ) 2) :
    0 < Quartet.semicircleDensity x := by
  unfold Quartet.semicircleDensity
  refine div_pos (Real.sqrt_pos.mpr ?_) (by positivity)
  nlinarith [hx.1, hx.2]

lemma continuous_melFiberEval (f : MelAlg) :
    Continuous (fun p : Base × ℝ × ℝ =>
      f (p.1, (clamp2 p.2.1, clamp2 p.2.2)) * Quartet.semicircleDensity p.2.2) := by
  have hc := continuous_clamp2
  have hd := Quartet.continuous_semicircleDensity
  have hmap : Continuous (fun p : Base × ℝ × ℝ => (p.1, (clamp2 p.2.1, clamp2 p.2.2))) :=
    continuous_fst.prodMk ((hc.comp (continuous_fst.comp continuous_snd)).prodMk
      (hc.comp (continuous_snd.comp continuous_snd)))
  exact (f.continuous.comp hmap).mul (hd.comp (continuous_snd.comp continuous_snd))

/-- Fiberwise integration against the product of two independent semicircle laws. -/
def melExpectFun (f : MelAlg) (s : Base) : ℝ :=
  ∫ u in (-2 : ℝ)..2,
    (∫ v in (-2 : ℝ)..2, f (s, (clamp2 u, clamp2 v)) * Quartet.semicircleDensity v) *
      Quartet.semicircleDensity u

lemma continuous_melExpectInner (f : MelAlg) :
    Continuous (fun p : Base × ℝ =>
      ∫ v in (-2 : ℝ)..2, f (p.1, (clamp2 p.2, clamp2 v)) * Quartet.semicircleDensity v) := by
  have hcont : Continuous (Function.uncurry fun (p : Base × ℝ) (v : ℝ) =>
      f (p.1, (clamp2 p.2, clamp2 v)) * Quartet.semicircleDensity v) := by
    have heq : (Function.uncurry fun (p : Base × ℝ) (v : ℝ) =>
        f (p.1, (clamp2 p.2, clamp2 v)) * Quartet.semicircleDensity v) =
        (fun q : Base × ℝ × ℝ =>
          f (q.1, (clamp2 q.2.1, clamp2 q.2.2)) * Quartet.semicircleDensity q.2.2) ∘
        (fun x : (Base × ℝ) × ℝ => (x.1.1, (x.1.2, x.2))) := rfl
    rw [heq]
    exact (continuous_melFiberEval f).comp
      ((continuous_fst.comp continuous_fst).prodMk
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont (-2) 2

lemma continuous_melExpectFun (f : MelAlg) : Continuous (melExpectFun f) := by
  have hcont : Continuous (Function.uncurry fun (s : Base) (u : ℝ) =>
      (∫ v in (-2 : ℝ)..2, f (s, (clamp2 u, clamp2 v)) * Quartet.semicircleDensity v) *
        Quartet.semicircleDensity u) :=
    (continuous_melExpectInner f).mul (Quartet.continuous_semicircleDensity.comp continuous_snd)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont (-2) 2

lemma abs_melExpectFun_le (f : MelAlg) (s : Base) :
    |melExpectFun f s| ≤ ‖f‖ := by
  have hinner : ∀ u ∈ Set.Icc (-2 : ℝ) 2,
      |∫ v in (-2 : ℝ)..2, f (s, (clamp2 u, clamp2 v)) * Quartet.semicircleDensity v| ≤ ‖f‖ := by
    intro u _
    have hint1 : IntervalIntegrable
        (fun v => f (s, (clamp2 u, clamp2 v)) * Quartet.semicircleDensity v) volume (-2) 2 := by
      have hc : Continuous (fun v => f (s, (clamp2 u, clamp2 v)) * Quartet.semicircleDensity v) :=
        (continuous_melFiberEval f).comp
          (continuous_const.prodMk (continuous_const.prodMk continuous_id))
      exact hc.intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun v => ‖f‖ * Quartet.semicircleDensity v) volume (-2) 2 :=
      (Quartet.continuous_semicircleDensity.const_mul ‖f‖).intervalIntegrable _ _
    calc |∫ v in (-2 : ℝ)..2, f (s, (clamp2 u, clamp2 v)) * Quartet.semicircleDensity v|
        ≤ ∫ v in (-2 : ℝ)..2, |f (s, (clamp2 u, clamp2 v)) * Quartet.semicircleDensity v| := by
          exact intervalIntegral.abs_integral_le_integral_abs (by norm_num)
      _ ≤ ∫ v in (-2 : ℝ)..2, ‖f‖ * Quartet.semicircleDensity v := by
          refine intervalIntegral.integral_mono_on (by norm_num) hint1.abs hint2 fun v _ => ?_
          rw [abs_mul, abs_of_nonneg (Quartet.semicircleDensity_nonneg v)]
          exact mul_le_mul_of_nonneg_right
            (by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm (s, (clamp2 u, clamp2 v)))
            (Quartet.semicircleDensity_nonneg v)
      _ = ‖f‖ := by
          rw [intervalIntegral.integral_const_mul, integral_semicircleDensity_eq_one', mul_one]
  have hint_out : IntervalIntegrable
      (fun u => (∫ v in (-2 : ℝ)..2, f (s, (clamp2 u, clamp2 v)) * Quartet.semicircleDensity v) *
        Quartet.semicircleDensity u) volume (-2) 2 :=
    (((continuous_melExpectInner f).comp (continuous_const.prodMk continuous_id)).mul
      Quartet.continuous_semicircleDensity).intervalIntegrable _ _
  have hint_const : IntervalIntegrable (fun u => ‖f‖ * Quartet.semicircleDensity u) volume (-2) 2 :=
    (Quartet.continuous_semicircleDensity.const_mul ‖f‖).intervalIntegrable _ _
  calc |melExpectFun f s|
      ≤ ∫ u in (-2 : ℝ)..2,
          |(∫ v in (-2 : ℝ)..2, f (s, (clamp2 u, clamp2 v)) * Quartet.semicircleDensity v) *
            Quartet.semicircleDensity u| := by
        exact intervalIntegral.abs_integral_le_integral_abs (by norm_num)
    _ ≤ ∫ u in (-2 : ℝ)..2, ‖f‖ * Quartet.semicircleDensity u := by
        refine intervalIntegral.integral_mono_on (by norm_num) hint_out.abs hint_const
          fun u hu => ?_
        rw [abs_mul, abs_of_nonneg (Quartet.semicircleDensity_nonneg u)]
        exact mul_le_mul_of_nonneg_right (hinner u hu) (Quartet.semicircleDensity_nonneg u)
    _ = ‖f‖ := by
        rw [intervalIntegral.integral_const_mul, integral_semicircleDensity_eq_one', mul_one]

/-- Contractive conditional expectation `melExpect : MelAlg →L[ℝ] B`. -/
def melExpect : MelAlg →L[ℝ] B :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨melExpectFun f, continuous_melExpectFun f⟩
      map_add' := fun f g => by
        ext s
        change melExpectFun (f + g) s = melExpectFun f s + melExpectFun g s
        unfold melExpectFun
        have hstep : ∀ u : ℝ,
            (∫ v in (-2 : ℝ)..2,
                (f (s, (clamp2 u, clamp2 v)) + g (s, (clamp2 u, clamp2 v))) *
                  Quartet.semicircleDensity v) =
              (∫ v in (-2 : ℝ)..2, f (s, (clamp2 u, clamp2 v)) * Quartet.semicircleDensity v) +
                ∫ v in (-2 : ℝ)..2, g (s, (clamp2 u, clamp2 v)) * Quartet.semicircleDensity v := by
          intro u
          simp_rw [add_mul]
          refine intervalIntegral.integral_add ?_ ?_
          · exact ((continuous_melFiberEval f).comp
              (continuous_const.prodMk (continuous_const.prodMk continuous_id))).intervalIntegrable
              _ _
          · exact ((continuous_melFiberEval g).comp
              (continuous_const.prodMk (continuous_const.prodMk continuous_id))).intervalIntegrable
              _ _
        change (∫ u in (-2 : ℝ)..2,
            (∫ v in (-2 : ℝ)..2,
                (f (s, (clamp2 u, clamp2 v)) + g (s, (clamp2 u, clamp2 v))) *
                  Quartet.semicircleDensity v) * Quartet.semicircleDensity u) = _
        simp_rw [hstep, add_mul]
        refine intervalIntegral.integral_add ?_ ?_
        · exact (((continuous_melExpectInner f).comp (continuous_const.prodMk continuous_id)).mul
            Quartet.continuous_semicircleDensity).intervalIntegrable _ _
        · exact (((continuous_melExpectInner g).comp (continuous_const.prodMk continuous_id)).mul
            Quartet.continuous_semicircleDensity).intervalIntegrable _ _
      map_smul' := fun r f => by
        ext s
        change melExpectFun (r • f) s = r * melExpectFun f s
        unfold melExpectFun
        simp_rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc,
          intervalIntegral.integral_const_mul]
        simp_rw [mul_assoc, intervalIntegral.integral_const_mul] }
    1 fun f => by
      rw [one_mul]
      refine ContinuousMap.norm_le _ (norm_nonneg f) |>.mpr fun s => ?_
      exact (Real.norm_eq_abs _).trans_le (abs_melExpectFun_le f s)

/-- Unital `ℝ`-algebra embedding of the base `B` into `MelAlg`. -/
def melBaseEmbed : B →ₐ[ℝ] MelAlg where
  toFun b := ⟨fun p => b p.1, b.continuous.comp continuous_fst⟩
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl
  map_zero' := by ext; rfl
  map_add' _ _ := by ext; rfl
  commutes' _ := by ext; rfl

@[simp] theorem melBaseEmbed_apply (b : B) (p : MellinDom) : melBaseEmbed b p = b p.1 := rfl

theorem melExpect_mul_iota (b : B) (f : MelAlg) :
    melExpect (melBaseEmbed b * f) = b * melExpect f := by
  ext s
  change melExpectFun (melBaseEmbed b * f) s = b s * melExpectFun f s
  unfold melExpectFun
  simp_rw [FunLike.coe_mul, Pi.mul_apply, melBaseEmbed_apply, mul_assoc,
    intervalIntegral.integral_const_mul]
  simp_rw [mul_assoc, intervalIntegral.integral_const_mul]

theorem melExpect_iota_mul (f : MelAlg) (b : B) :
    melExpect (f * melBaseEmbed b) = melExpect f * b := by
  rw [mul_comm, melExpect_mul_iota, mul_comm]

theorem melExpect_one : melExpect 1 = 1 := by
  ext s
  change melExpectFun 1 s = 1
  unfold melExpectFun
  simp_rw [FunLike.coe_one, Pi.one_apply, one_mul, integral_semicircleDensity_eq_one',
    one_mul, integral_semicircleDensity_eq_one']

theorem melExpect_iota (b : B) : melExpect (melBaseEmbed b) = b := by
  have h := melExpect_mul_iota b 1
  rw [mul_one, melExpect_one, mul_one] at h
  exact h

theorem melExpect_nonneg {f : MelAlg} (hf : ∀ p, 0 ≤ f p) (s : Base) :
    0 ≤ melExpect f s := by
  change 0 ≤ melExpectFun f s
  unfold melExpectFun
  refine intervalIntegral.integral_nonneg (by norm_num) fun u _ => ?_
  refine mul_nonneg ?_ (Quartet.semicircleDensity_nonneg u)
  refine intervalIntegral.integral_nonneg (by norm_num) fun v _ => ?_
  exact mul_nonneg (hf _) (Quartet.semicircleDensity_nonneg v)

theorem melExpect_strict {f : MelAlg} (hf : ∀ p, 0 ≤ f p) {p₀ : MellinDom} (hp₀ : 0 < f p₀) :
    0 < melExpect f p₀.1 := by
  let γ : ℝ → MellinDom := fun t =>
    (p₀.1, (clamp2 ((1 - t) * p₀.2.1.val), clamp2 ((1 - t) * p₀.2.2.val)))
  have hγ_cont : Continuous γ :=
    continuous_const.prodMk
      ((continuous_clamp2.comp ((continuous_const.sub continuous_id).mul continuous_const)).prodMk
        (continuous_clamp2.comp ((continuous_const.sub continuous_id).mul continuous_const)))
  have hγ0 : γ 0 = p₀ := by
    refine Prod.ext rfl (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
    · simpa [γ] using clamp2_val_of_mem p₀.2.1.property
    · simpa [γ] using clamp2_val_of_mem p₀.2.2.property
  have hcont_fγ : Continuous (fun t => f (γ t)) := f.continuous.comp hγ_cont
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < f (γ t) :=
    hcont_fγ.continuousAt.eventually (by
      change ∀ᶠ y in 𝓝 (f (γ 0)), 0 < y
      rw [hγ0]; exact lt_mem_nhds hp₀)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  let t₁ : ℝ := min (δ / 2) (1 / 2)
  have ht₁_pos : 0 < t₁ := lt_min (half_pos hδ) (by norm_num)
  have ht₁_lt1 : t₁ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have ht₁_ltδ : |t₁| < δ := by
    rw [abs_of_pos ht₁_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hf1 : 0 < f (γ t₁) := hball (by simpa [Real.dist_eq] using ht₁_ltδ)
  let u₁ : ℝ := (1 - t₁) * p₀.2.1.val
  let v₁ : ℝ := (1 - t₁) * p₀.2.2.val
  have hu₁ : u₁ ∈ Set.Ioo (-2 : ℝ) 2 := by
    have h1 := p₀.2.1.property.1
    have h2 := p₀.2.1.property.2
    constructor <;> nlinarith
  have hv₁ : v₁ ∈ Set.Ioo (-2 : ℝ) 2 := by
    have h1 := p₀.2.2.property.1
    have h2 := p₀.2.2.property.2
    constructor <;> nlinarith
  have hinner_pos :
      0 < ∫ v in (-2 : ℝ)..2, f (p₀.1, (clamp2 u₁, clamp2 v)) * Quartet.semicircleDensity v := by
    have h0 : (∫ _ in (-2 : ℝ)..2, (0 : ℝ)) = 0 := by simp
    rw [← h0]
    refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (by norm_num : (-2 : ℝ) < 2) continuousOn_const
      ((continuous_melFiberEval f).comp
        (continuous_const.prodMk (continuous_const.prodMk continuous_id))).continuousOn
      (fun v _ => mul_nonneg (hf _) (Quartet.semicircleDensity_nonneg v))
      ⟨v₁, ⟨hv₁.1.le, hv₁.2.le⟩, mul_pos hf1 (semicircleDensity_pos_of_mem_Ioo hv₁)⟩
  change 0 < melExpectFun f p₀.1
  unfold melExpectFun
  have h0 : (∫ _ in (-2 : ℝ)..2, (0 : ℝ)) = 0 := by simp
  rw [← h0]
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (by norm_num : (-2 : ℝ) < 2) continuousOn_const
    (((continuous_melExpectInner f).comp (continuous_const.prodMk continuous_id)).mul
      Quartet.continuous_semicircleDensity).continuousOn
    (fun u _ => mul_nonneg
      (intervalIntegral.integral_nonneg (by norm_num) fun v _ =>
        mul_nonneg (hf _) (Quartet.semicircleDensity_nonneg v))
      (Quartet.semicircleDensity_nonneg u))
    ⟨u₁, ⟨hu₁.1.le, hu₁.2.le⟩, mul_pos hinner_pos (semicircleDensity_pos_of_mem_Ioo hu₁)⟩

/-- Complete positivity of `melExpect : MelAlg →L[ℝ] B`. -/
theorem melExpect_cp {N : ℕ} {M : Fin N → Fin N → B} (hM : BMatrixPos N M)
    (f : Fin N → MelAlg) :
    BMatrixPos N (fun i j => melExpect (f i * melBaseEmbed (M i j) * f j)) := by
  refine ⟨fun i j => ?_, fun s c => ?_⟩
  · dsimp only
    rw [hM.1 i j]; congr 1; ring
  · let F : MelAlg := ∑ i, ∑ j, (c i * c j) • (f i * melBaseEmbed (M i j) * f j)
    have hF_nn : ∀ p : MellinDom, 0 ≤ F p := fun p => by
      simp only [F, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
        Pi.smul_apply, smul_eq_mul, FunLike.coe_mul, Pi.mul_apply, melBaseEmbed_apply]
      have hrew : (∑ i : Fin N, ∑ j : Fin N, c i * c j * (f i p * M i j p.1 * f j p)) =
          ∑ i : Fin N, ∑ j : Fin N, (c i * f i p) * M i j p.1 * (c j * f j p) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hrew]
      exact hM.2 p.1 (fun i => c i * f i p)
    have hEF := melExpect_nonneg hF_nn s
    simp only [F, map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at hEF
    have hrew : (∑ i : Fin N, ∑ j : Fin N,
          c i * melExpect (f i * melBaseEmbed (M i j) * f j) s * c j) =
        ∑ i : Fin N, ∑ j : Fin N,
          c i * c j * melExpect (f i * melBaseEmbed (M i j) * f j) s :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hrew]
    exact hEF

/-- First standard semicircle variable `h₀(s, u, v) = u` in `MelAlg`. -/
def melH0 : MelAlg :=
  ⟨fun p => p.2.1.val, continuous_subtypeVal.comp (continuous_fst.comp continuous_snd)⟩

/-- Second standard semicircle variable `h₁(s, u, v) = v` in `MelAlg`. -/
def melH1 : MelAlg :=
  ⟨fun p => p.2.2.val, continuous_subtypeVal.comp (continuous_snd.comp continuous_snd)⟩

/-- Unscaled Mellin basis generator `Φ_{1,0} = (h₀ + h₁) / 4` in `MelAlg`. -/
def melPhi10 : MelAlg := (1 / 4 : ℝ) • (melH0 + melH1)

/-- Scaled Mellin variable `Y = β₆ (h₀ + h₁) / 2` in `MelAlg`. -/
def melY : MelAlg := (β₆ / 2 : ℝ) • (melH0 + melH1)

theorem melY_apply (p : MellinDom) : melY p = β₆ * ((p.2.1.val + p.2.2.val) / 2) := by
  change (β₆ / 2) * (p.2.1.val + p.2.2.val) = _
  ring

theorem row5ScaleY_smul_melPhi10 :
    row5ScaleY (Quartet.qParamB : ℝ) • melPhi10 = melY := by
  ext p
  change (3 * (Quartet.qParamB : ℝ) / 2) * ((1 / 4 : ℝ) * (p.2.1.val + p.2.2.val)) =
    (β₆ / 2) * (p.2.1.val + p.2.2.val)
  have hβ : β₆ = 3 * (Quartet.qParamB : ℝ) / 4 := by
    simp only [Quartet.qParamBeta, Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat]
  rw [hβ]
  ring

lemma integral_semicircleSum_moment (n : ℕ) :
    (∫ u in (-2 : ℝ)..2,
      (∫ v in (-2 : ℝ)..2, ((u + v) / 2) ^ n * Quartet.semicircleDensity v) *
        Quartet.semicircleDensity u) = moment n := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [← two_mul, Quartet.integral_semicircleSum_even, moment_even]
  · rw [Quartet.integral_semicircleSum_odd, moment_odd]

theorem melExpect_melY_pow (n : ℕ) :
    melExpect (melY ^ n) = (β₆ ^ n * moment n) • (1 : B) := by
  ext s
  change melExpectFun (melY ^ n) s = β₆ ^ n * moment n * 1
  rw [mul_one, melExpectFun]
  have hcongr : (∫ u in (-2 : ℝ)..2,
        (∫ v in (-2 : ℝ)..2, (melY ^ n) (s, (clamp2 u, clamp2 v)) *
          Quartet.semicircleDensity v) * Quartet.semicircleDensity u) =
      ∫ u in (-2 : ℝ)..2,
        (∫ v in (-2 : ℝ)..2, (β₆ ^ n * ((u + v) / 2) ^ n) *
          Quartet.semicircleDensity v) * Quartet.semicircleDensity u := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le (by norm_num : (-2 : ℝ) ≤ 2)] at hu
    congr 1
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [Set.uIcc_of_le (by norm_num : (-2 : ℝ) ≤ 2)] at hv
    change (melY (s, (clamp2 u, clamp2 v))) ^ n * _ = _
    rw [melY_apply, clamp2_val_of_mem hu, clamp2_val_of_mem hv, mul_pow]
  rw [hcongr]
  simp_rw [mul_assoc, intervalIntegral.integral_const_mul]
  simp_rw [mul_assoc, intervalIntegral.integral_const_mul]
  rw [integral_semicircleSum_moment]

theorem melExpect_melY : melExpect melY = 0 := by
  have h := melExpect_melY_pow 1
  rw [pow_one, pow_one, show moment 1 = 0 from moment_odd 0, mul_zero, zero_smul] at h
  exact h

theorem melExpect_melY_sq : melExpect (melY ^ 2) = (β₆ ^ 2 / 2) • (1 : B) := by
  have h := melExpect_melY_pow 2
  have hm2 : moment 2 = 1 / 2 := by
    have h1 := moment_even 1
    have hnum : Quartet.semicircleSumEvenNum 1 = 2 := by decide
    have h2 : (Quartet.semicircleSumEvenMoment 1 : ℝ) = 1 / 2 := by
      rw [Quartet.semicircleSumEvenMoment, hnum]
      norm_num
    exact h1.trans h2
  rw [hm2] at h
  convert h using 2
  ring

theorem semicircleAvgRTransform_neg (β t : ℝ) :
    semicircleAvgRTransform β (-t) = -semicircleAvgRTransform β t := by
  unfold semicircleAvgRTransform
  rw [← tsum_neg]
  refine tsum_congr fun j => ?_
  unfold rTerm
  rcases Nat.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hodd : cumulant (k + k + 1) = 0 := by
      rw [← two_mul]
      exact cumulant_odd k
    simp [hodd]
  · rw [Odd.neg_pow ⟨k, rfl⟩]
    ring

theorem baseRTransform_avg_apply_B (g : B)
    (hg : ‖g‖ < Quartet.semicircleCauchy β₆ (2 * β₆ + 1)) (s : Base) :
    baseRTransform (avgCumulant β₆) g s = semicircleAvgRTransform β₆ (g s) := by
  have hβ : 0 < β₆ := by norm_num [Quartet.qParamBeta, Quartet.qParamB]
  let r : ℝ := Quartet.semicircleCauchy β₆ (2 * β₆ + 1)
  have hr : 0 < r := semicircleCauchy_pos hβ (by linarith)
  have hs : Summable fun j => |avgCumulant β₆ (j + 1)| * r ^ j :=
    avgCumulant_radius hβ (by linarith)
  have hsum : Summable (fun j => avgCumulant β₆ (j + 1) • g ^ j) :=
    (baseRTransform_bound hr hs hg.le).1.of_norm
  let ev : B →L[ℝ] ℝ :=
    { toFun := fun u => u s
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := continuous_eval_const s }
  have ht := hsum.hasSum.map ev ev.continuous
  have heq : HasSum (rTerm β₆ (g s)) (baseRTransform (avgCumulant β₆) g s) := by
    refine ht.congr_fun fun j => ?_
    change rTerm β₆ (g s) j = avgCumulant β₆ (j + 1) * (g s) ^ j
    rfl
  exact heq.tsum_eq.symm

lemma semicircleCauchy_neg_arg {β x : ℝ} :
    (∫ u in (-2 : ℝ)..2,
      (∫ v in (-2 : ℝ)..2, (x + β * ((u + v) / 2))⁻¹ * Quartet.semicircleDensity v) *
        Quartet.semicircleDensity u) = Quartet.semicircleCauchy β x := by
  unfold Quartet.semicircleCauchy
  have houter := intervalIntegral.integral_comp_neg
    (f := fun u => (∫ v in (-2 : ℝ)..2, (x + β * ((u + v) / 2))⁻¹ *
      Quartet.semicircleDensity v) * Quartet.semicircleDensity u) (a := (-2 : ℝ)) (b := 2)
  simp only [neg_neg] at houter
  rw [← houter]
  refine intervalIntegral.integral_congr fun u _ => ?_
  rw [Quartet.semicircleDensity_neg]
  congr 1
  have hinner := intervalIntegral.integral_comp_neg
    (f := fun v => (x + β * ((-u + v) / 2))⁻¹ * Quartet.semicircleDensity v)
    (a := (-2 : ℝ)) (b := 2)
  simp only [neg_neg] at hinner
  rw [← hinner]
  refine intervalIntegral.integral_congr fun v _ => ?_
  rw [Quartet.semicircleDensity_neg]
  congr 1
  congr 1
  ring

lemma melExpect_eq_of_fiber_eq {f g : MelAlg} {s : Base}
    (h : ∀ q : MellinFiber, f (s, q) = g (s, q)) :
    melExpect f s = melExpect g s := by
  change melExpectFun f s = melExpectFun g s
  unfold melExpectFun
  refine intervalIntegral.integral_congr fun u _ => ?_
  congr 1
  refine intervalIntegral.integral_congr fun v _ => ?_
  rw [h (clamp2 u, clamp2 v)]

lemma melExpect_inv_sub_eq {x : ℝ} (hx : 2 * β₆ < x) (s : Base) :
    let hβ : 0 < β₆ := by norm_num [Quartet.qParamBeta, Quartet.qParamB]
    let f : MelAlg := ⟨fun p => (x - melY p)⁻¹,
      (continuous_const.sub melY.continuous).inv₀ fun p => by
        have h1 := p.2.1.property.2
        have h2 := p.2.2.property.2
        have hy : melY p ≤ 2 * β₆ := by
          rw [melY_apply]
          have : (p.2.1.val + p.2.2.val) / 2 ≤ 2 := by linarith
          nlinarith
        exact (sub_pos.mpr (by linarith : melY p < x)).ne'⟩
    melExpect f s = Quartet.semicircleCauchy β₆ x := by
  intro hβ f
  change melExpectFun f s = Quartet.semicircleCauchy β₆ x
  unfold melExpectFun Quartet.semicircleCauchy
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [Set.uIcc_of_le (by norm_num : (-2 : ℝ) ≤ 2)] at hu
  congr 1
  refine intervalIntegral.integral_congr fun v hv => ?_
  rw [Set.uIcc_of_le (by norm_num : (-2 : ℝ) ≤ 2)] at hv
  change (x - melY (s, (clamp2 u, clamp2 v)))⁻¹ * _ = _
  rw [melY_apply, clamp2_val_of_mem hu, clamp2_val_of_mem hv]

lemma melExpect_inv_add_eq {x : ℝ} (hx : 2 * β₆ < x) (s : Base) :
    let hβ : 0 < β₆ := by norm_num [Quartet.qParamBeta, Quartet.qParamB]
    let f : MelAlg := ⟨fun p => (x + melY p)⁻¹,
      (continuous_const.add melY.continuous).inv₀ fun p => by
        have h1 := p.2.1.property.1
        have h2 := p.2.2.property.1
        have hy : -(2 * β₆) ≤ melY p := by
          rw [melY_apply]
          have : -2 ≤ (p.2.1.val + p.2.2.val) / 2 := by linarith
          nlinarith
        exact (by linarith : (0 : ℝ) < x + melY p).ne'⟩
    melExpect f s = Quartet.semicircleCauchy β₆ x := by
  intro hβ f
  change melExpectFun f s = Quartet.semicircleCauchy β₆ x
  rw [← semicircleCauchy_neg_arg (β := β₆) (x := x)]
  unfold melExpectFun
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [Set.uIcc_of_le (by norm_num : (-2 : ℝ) ≤ 2)] at hu
  congr 1
  refine intervalIntegral.integral_congr fun v hv => ?_
  rw [Set.uIcc_of_le (by norm_num : (-2 : ℝ) ≤ 2)] at hv
  change (x + melY (s, (clamp2 u, clamp2 v)))⁻¹ * _ = _
  rw [melY_apply, clamp2_val_of_mem hu, clamp2_val_of_mem hv]

lemma melCenteredDenom_pos (g : B)
    (hg : ‖g‖ < Quartet.semicircleCauchy β₆ (2 * β₆ + 1)) (p : MellinDom) :
    0 < (1 - (melY - melBaseEmbed (baseRTransform (avgCumulant β₆) g)) * melBaseEmbed g) p := by
  have hβ : 0 < β₆ := by norm_num [Quartet.qParamBeta, Quartet.qParamB]
  let r : ℝ := Quartet.semicircleCauchy β₆ (2 * β₆ + 1)
  let t : ℝ := g p.1
  let y : ℝ := melY p
  have hy_le : |y| ≤ 2 * β₆ := by
    dsimp only [y]
    rw [melY_apply, abs_mul, abs_of_pos hβ]
    have h1 := p.2.1.property
    have h2 := p.2.2.property
    have huv : |(p.2.1.val + p.2.2.val) / 2| ≤ 2 := abs_le.mpr ⟨by linarith [h1.1, h2.1],
      by linarith [h1.2, h2.2]⟩
    nlinarith
  have ht_lt : |t| < r := by
    simpa only [t, Real.norm_eq_abs] using (g.norm_coe_le_norm p.1).trans_lt hg
  have hR : baseRTransform (avgCumulant β₆) g p.1 = semicircleAvgRTransform β₆ t :=
    baseRTransform_avg_apply_B g hg p.1
  have hd_eq :
      (1 - (melY - melBaseEmbed (baseRTransform (avgCumulant β₆) g)) * melBaseEmbed g) p =
        1 - (y - semicircleAvgRTransform β₆ t) * t := by
    change 1 - (melY p - baseRTransform (avgCumulant β₆) g p.1) * g p.1 = _
    rw [hR]
  rw [hd_eq]
  rcases lt_trichotomy t 0 with ht_neg | ht_zero | ht_pos
  · let t' : ℝ := -t
    have ht'_pos : 0 < t' := neg_pos.mpr ht_neg
    have ht'_le : t' ≤ r := by
      have hlt : t' < r := by simpa only [t', abs_of_neg ht_neg] using ht_lt
      exact hlt.le
    obtain ⟨hx', _⟩ := semicircleCauchy_rTransform hβ (by linarith : 2 * β₆ < 2 * β₆ + 1)
      ⟨ht'_pos, ht'_le⟩
    have hRneg : semicircleAvgRTransform β₆ t = -semicircleAvgRTransform β₆ t' := by
      rw [show t = -t' by ring, semicircleAvgRTransform_neg]
    have hrew : 1 - (y - semicircleAvgRTransform β₆ t) * t =
        t' * (1 / t' + semicircleAvgRTransform β₆ t' + y) := by
      rw [hRneg, show t = -t' by ring]
      field_simp [ht'_pos.ne']
      ring
    rw [hrew]
    have hy_ge : -(2 * β₆) ≤ y := (abs_le.mp hy_le).1
    exact mul_pos ht'_pos (by linarith)
  · rw [ht_zero, mul_zero, sub_zero]
    exact zero_lt_one
  · have ht_le : t ≤ r := by
      have hlt : t < r := by simpa only [abs_of_pos ht_pos] using ht_lt
      exact hlt.le
    obtain ⟨hx, _⟩ := semicircleCauchy_rTransform hβ (by linarith : 2 * β₆ < 2 * β₆ + 1)
      ⟨ht_pos, ht_le⟩
    have hrew : 1 - (y - semicircleAvgRTransform β₆ t) * t =
        t * (1 / t + semicircleAvgRTransform β₆ t - y) := by
      field_simp [ht_pos.ne']
      ring
    rw [hrew]
    have hy_ub : y ≤ 2 * β₆ := (abs_le.mp hy_le).2
    exact mul_pos ht_pos (by linarith)

/-- Pointwise inverse Cauchy-transform identity in `MelAlg`: for every `g : B` with
`‖g‖ < semicircleCauchy β₆ (2 * β₆ + 1)`, the resolvent denominator
`1 - (melY - R(g)) * g` is strictly positive everywhere on `MellinDom`, hence invertible in
`MelAlg`, and the fiber expectation of `(1 - (melY - R(g)) * g)⁻¹ * (melY - R(g))` vanishes. -/
theorem melCenteredResolvent_exists (g : B)
    (hg : ‖g‖ < Quartet.semicircleCauchy β₆ (2 * β₆ + 1)) :
    let X : MelAlg := melY - melBaseEmbed (baseRTransform (avgCumulant β₆) g)
    let G : MelAlg := melBaseEmbed g
    ∃ inv : MelAlg, (1 - X * G) * inv = 1 ∧ inv * (1 - X * G) = 1 ∧
      melExpect (inv * X) = 0 := by
  have hβ : 0 < β₆ := by norm_num [Quartet.qParamBeta, Quartet.qParamB]
  let r : ℝ := Quartet.semicircleCauchy β₆ (2 * β₆ + 1)
  let X : MelAlg := melY - melBaseEmbed (baseRTransform (avgCumulant β₆) g)
  let G : MelAlg := melBaseEmbed g
  let denom : MelAlg := 1 - X * G
  have hdenom_pos : ∀ p : MellinDom, 0 < denom p := melCenteredDenom_pos g hg
  let inv : MelAlg := ⟨fun p => (denom p)⁻¹, denom.continuous.inv₀ fun p => (hdenom_pos p).ne'⟩
  refine ⟨inv, ?_, ?_, ?_⟩
  · ext p
    change denom p * (denom p)⁻¹ = 1
    exact mul_inv_cancel₀ (hdenom_pos p).ne'
  · ext p
    change (denom p)⁻¹ * denom p = 1
    exact inv_mul_cancel₀ (hdenom_pos p).ne'
  · ext s
    let t : ℝ := g s
    have ht_lt : |t| < r := by
      simpa only [t, Real.norm_eq_abs] using (g.norm_coe_le_norm s).trans_lt hg
    have hR : baseRTransform (avgCumulant β₆) g s = semicircleAvgRTransform β₆ t :=
      baseRTransform_avg_apply_B g hg s
    rcases lt_trichotomy t 0 with ht_neg | ht_zero | ht_pos
    · let t' : ℝ := -t
      have ht'_pos : 0 < t' := neg_pos.mpr ht_neg
      have ht'_le : t' ≤ r := by
        have hlt : t' < r := by simpa only [t', abs_of_neg ht_neg] using ht_lt
        exact hlt.le
      obtain ⟨hx', hC'⟩ := semicircleCauchy_rTransform hβ (by linarith : 2 * β₆ < 2 * β₆ + 1)
        ⟨ht'_pos, ht'_le⟩
      let x' : ℝ := 1 / t' + semicircleAvgRTransform β₆ t'
      have hRneg : semicircleAvgRTransform β₆ t = -semicircleAvgRTransform β₆ t' := by
        rw [show t = -t' by ring, semicircleAvgRTransform_neg]
      let fAdd : MelAlg := ⟨fun p => (x' + melY p)⁻¹,
        (continuous_const.add melY.continuous).inv₀ fun p => by
          have hy : -(2 * β₆) ≤ melY p := by
            rw [melY_apply]
            have : -2 ≤ (p.2.1.val + p.2.2.val) / 2 := by
              linarith [p.2.1.property.1, p.2.2.property.1]
            nlinarith
          exact (by linarith : (0 : ℝ) < x' + melY p).ne'⟩
      let F : MelAlg := (-(1 / t')) • ((1 / t') • fAdd - 1)
      have hfib : ∀ q : MellinFiber, (inv * X) (s, q) = F (s, q) := fun q => by
        let y : ℝ := melY (s, q)
        have hy_pos : 0 < x' + y := by
          have hy : -(2 * β₆) ≤ y := by
            dsimp only [y]
            rw [melY_apply]
            have : -2 ≤ (q.1.val + q.2.val) / 2 := by linarith [q.1.property.1, q.2.property.1]
            nlinarith
          linarith
        change (1 - (y - baseRTransform (avgCumulant β₆) g s) * g s)⁻¹ *
            (y - baseRTransform (avgCumulant β₆) g s) =
          -(1 / t') * ((1 / t') * (x' + y)⁻¹ - 1)
        rw [hR, hRneg]
        change (1 - (y - -semicircleAvgRTransform β₆ t') * t)⁻¹ *
            (y - -semicircleAvgRTransform β₆ t') = _
        rw [show t = -t' by ring]
        have hden : 1 - (y - -semicircleAvgRTransform β₆ t') * -t' = t' * (x' + y) := by
          dsimp only [x']
          field_simp [ht'_pos.ne']
          ring
        have hnum : y - -semicircleAvgRTransform β₆ t' = (x' + y) - 1 / t' := by
          dsimp only [x']; ring
        rw [hden, hnum]
        field_simp [ht'_pos.ne', hy_pos.ne']
        ring
      rw [melExpect_eq_of_fiber_eq hfib]
      change melExpect ((-(1 / t')) • ((1 / t') • fAdd - 1)) s = 0
      rw [map_smul, map_sub, map_smul, melExpect_one]
      change -(1 / t') * ((1 / t') * melExpect fAdd s - 1) = 0
      have hfA : melExpect fAdd s = Quartet.semicircleCauchy β₆ x' :=
        melExpect_inv_add_eq hx' s
      rw [hfA, hC']
      field_simp [ht'_pos.ne']
      ring
    · have hfib : ∀ q : MellinFiber, (inv * X) (s, q) = melY (s, q) := fun q => by
        change (1 - (melY (s, q) - baseRTransform (avgCumulant β₆) g s) * g s)⁻¹ *
            (melY (s, q) - baseRTransform (avgCumulant β₆) g s) = melY (s, q)
        rw [hR]
        change (1 - (melY (s, q) - semicircleAvgRTransform β₆ t) * t)⁻¹ *
            (melY (s, q) - semicircleAvgRTransform β₆ t) = melY (s, q)
        rw [ht_zero, semicircleAvgRTransform_zero]
        ring
      rw [melExpect_eq_of_fiber_eq hfib, melExpect_melY]
    · have ht_le : t ≤ r := by
        have hlt : t < r := by simpa only [abs_of_pos ht_pos] using ht_lt
        exact hlt.le
      obtain ⟨hx, hC⟩ := semicircleCauchy_rTransform hβ (by linarith : 2 * β₆ < 2 * β₆ + 1)
        ⟨ht_pos, ht_le⟩
      let x : ℝ := 1 / t + semicircleAvgRTransform β₆ t
      let fSub : MelAlg := ⟨fun p => (x - melY p)⁻¹,
        (continuous_const.sub melY.continuous).inv₀ fun p => by
          have hy : melY p ≤ 2 * β₆ := by
            rw [melY_apply]
            have : (p.2.1.val + p.2.2.val) / 2 ≤ 2 := by
              linarith [p.2.1.property.2, p.2.2.property.2]
            nlinarith
          exact (sub_pos.mpr (by linarith : melY p < x)).ne'⟩
      let F : MelAlg := (1 / t) • ((1 / t) • fSub - 1)
      have hfib : ∀ q : MellinFiber, (inv * X) (s, q) = F (s, q) := fun q => by
        let y : ℝ := melY (s, q)
        have hy_pos : 0 < x - y := by
          have hy : y ≤ 2 * β₆ := by
            dsimp only [y]
            rw [melY_apply]
            have : (q.1.val + q.2.val) / 2 ≤ 2 := by linarith [q.1.property.2, q.2.property.2]
            nlinarith
          linarith
        change (1 - (y - baseRTransform (avgCumulant β₆) g s) * g s)⁻¹ *
            (y - baseRTransform (avgCumulant β₆) g s) =
          (1 / t) * ((1 / t) * (x - y)⁻¹ - 1)
        rw [hR]
        change (1 - (y - semicircleAvgRTransform β₆ t) * t)⁻¹ *
            (y - semicircleAvgRTransform β₆ t) = _
        have hden : 1 - (y - semicircleAvgRTransform β₆ t) * t = t * (x - y) := by
          dsimp only [x]
          field_simp [ht_pos.ne']
          ring
        have hnum : y - semicircleAvgRTransform β₆ t = 1 / t - (x - y) := by
          dsimp only [x]; ring
        rw [hden, hnum]
        field_simp [ht_pos.ne', hy_pos.ne']
      rw [melExpect_eq_of_fiber_eq hfib]
      change melExpect ((1 / t) • ((1 / t) • fSub - 1)) s = 0
      rw [map_smul, map_sub, map_smul, melExpect_one]
      change (1 / t) * ((1 / t) * melExpect fSub s - 1) = 0
      have hfS : melExpect fSub s = Quartet.semicircleCauchy β₆ x :=
        melExpect_inv_sub_eq hx s
      rw [hfS, hC]
      field_simp [ht_pos.ne']
      ring

end MellinAlgebra

/-! ## Section 3: Pre-Hilbert alternating-word space, left actions, and right actions -/

section AlternatingPreHilbert

abbrev ιA (b : B) : A := baseEmbed quartetSymModel b

lemma ιA_one : ιA 1 = 1 := Subtype.ext (map_one quartetMulBase)

lemma ιA_zero : ιA 0 = 0 := Subtype.ext (map_zero quartetMulBase)

lemma ιA_add (u v : B) : ιA (u + v) = ιA u + ιA v :=
  Subtype.ext (map_add quartetMulBase u v)

lemma ιA_sub (u v : B) : ιA (u - v) = ιA u - ιA v :=
  Subtype.ext (map_sub quartetMulBase u v)

lemma ιA_mul (u v : B) : ιA (u * v) = ιA u * ιA v :=
  Subtype.ext (map_mul quartetMulBase u v)

lemma ιA_smul (r : ℝ) (u : B) : ιA (r • u) = r • ιA u :=
  Subtype.ext (map_smul quartetMulBase r u)

lemma EA_one : quartetSymModel.E 1 = 1 := quartetSymModel.unital

lemma EA_iota (b : B) : quartetSymModel.E (ιA b) = b := baseEmbed_retract quartetSymModel b

lemma EA_mul_left (b : B) (a : A) :
    quartetSymModel.E (ιA b * a) = b * quartetSymModel.E a := by
  have h := quartetSymModel.bimodule b a 1
  change quartetSymModel.E (ιA b * a * ιA 1) = b * quartetSymModel.E a * 1 at h
  rwa [ιA_one, mul_one, mul_one] at h

lemma EA_mul_right (a : A) (b : B) :
    quartetSymModel.E (a * ιA b) = quartetSymModel.E a * b := by
  have h := quartetSymModel.bimodule 1 a b
  change quartetSymModel.E (ιA 1 * a * ιA b) = 1 * quartetSymModel.E a * b at h
  rwa [ιA_one, one_mul, one_mul] at h

set_option synthInstance.maxHeartbeats 100000 in -- instance search on the subalgebra `A`
lemma EA_add (x y : A) : quartetSymModel.E (x + y) = quartetSymModel.E x + quartetSymModel.E y :=
  map_add quartetSymModel.E x y

set_option synthInstance.maxHeartbeats 100000 in -- instance search on the subalgebra `A`
lemma EA_sub (x y : A) : quartetSymModel.E (x - y) = quartetSymModel.E x - quartetSymModel.E y :=
  map_sub quartetSymModel.E x y

set_option synthInstance.maxHeartbeats 100000 in -- instance search on the subalgebra `A`
lemma EA_smul (r : ℝ) (x : A) : quartetSymModel.E (r • x) = r • quartetSymModel.E x :=
  map_smul quartetSymModel.E r x

set_option synthInstance.maxHeartbeats 100000 in -- instance search on the subalgebra `A`
lemma EA_zero : quartetSymModel.E 0 = 0 := ContinuousLinearMap.map_zero _

set_option synthInstance.maxHeartbeats 100000 in -- instance search on the subalgebra `A`
lemma EA_sandwich_zero (x y : A) : quartetSymModel.E (x * ιA 0 * y) = 0 := by
  rw [ιA_zero, mul_zero, zero_mul]
  exact ContinuousLinearMap.map_zero _

lemma EA_mul_left3 (b : B) (x y : A) :
    quartetSymModel.E (ιA b * x * y) = b * quartetSymModel.E (x * y) := by
  rw [mul_assoc, EA_mul_left]

/-- Centered elements of `quartetSymModel.dom`. -/
abbrev DetCenter := {a : A // quartetSymModel.E a = 0}

/-- Centered elements of `MelAlg`. -/
abbrev MelCenter := {f : MelAlg // melExpect f = 0}

/-- Center an element of `A` by subtracting its base conditional expectation. -/
def centerA (a : A) : DetCenter :=
  ⟨a - ιA (quartetSymModel.E a), by
    rw [map_sub, EA_iota, sub_self]⟩

/-- Center an element of `MelAlg` by subtracting its fiber conditional expectation. -/
def centerS (f : MelAlg) : MelCenter :=
  ⟨f - melBaseEmbed (melExpect f), by
    rw [map_sub, melExpect_iota, sub_self]⟩

lemma centerA_val (a : A) : (centerA a).val = a - ιA (quartetSymModel.E a) := rfl

lemma centerS_val (f : MelAlg) : (centerS f).val = f - melBaseEmbed (melExpect f) := rfl

lemma centerA_eq_self {a : DetCenter} : centerA a.val = a := by
  apply Subtype.ext
  rw [centerA_val, a.property, ιA_zero, sub_zero]

lemma centerS_eq_self {f : MelCenter} : centerS f.val = f := by
  apply Subtype.ext
  rw [centerS_val, f.property, map_zero, sub_zero]

lemma centerA_iota (b : B) : (centerA (ιA b)).val = 0 := by
  rw [centerA_val, EA_iota, sub_self]

lemma centerS_iota (b : B) : (centerS (melBaseEmbed b)).val = 0 := by
  rw [centerS_val, melExpect_iota, sub_self]

/-- Left `B`-action on `DetCenter`. -/
def mulLeftBA (b : B) (a : DetCenter) : DetCenter :=
  ⟨ιA b * a.val, by rw [EA_mul_left, a.property, mul_zero]⟩

/-- Right `B`-action on `DetCenter`. -/
def mulRightBA (a : DetCenter) (b : B) : DetCenter :=
  ⟨a.val * ιA b, by rw [EA_mul_right, a.property, zero_mul]⟩

/-- `B`-action on `MelCenter` (commutative). -/
def mulBS (b : B) (f : MelCenter) : MelCenter :=
  ⟨melBaseEmbed b * f.val, by rw [melExpect_mul_iota, f.property, mul_zero]⟩

lemma mulLeftBA_val (b : B) (a : DetCenter) : (mulLeftBA b a).val = ιA b * a.val := rfl

lemma mulRightBA_val (a : DetCenter) (b : B) : (mulRightBA a b).val = a.val * ιA b := rfl

lemma mulBS_val (b : B) (f : MelCenter) : (mulBS b f).val = melBaseEmbed b * f.val := rfl

lemma symAdj_detCenter_E (a : DetCenter) :
    quartetSymModel.E (symAdj a.val) = 0 := by
  rw [quartetSymE_symAdj, a.property]

lemma EA_symAdj_centerA_left (a : A) (a₂ : DetCenter) :
    quartetSymModel.E (symAdj (centerA a).val * a₂.val) =
      quartetSymModel.E (symAdj a * a₂.val) := by
  rw [centerA_val, symAdj_sub, symAdj_baseEmbed, sub_mul, map_sub, EA_mul_left, a₂.property,
    mul_zero, sub_zero]

lemma EA_symAdj_centerA_right (a₁ : DetCenter) (a : A) :
    quartetSymModel.E (symAdj a₁.val * (centerA a).val) =
      quartetSymModel.E (symAdj a₁.val * a) := by
  rw [centerA_val, mul_sub, map_sub, EA_mul_right, symAdj_detCenter_E, zero_mul, sub_zero]

lemma ES_centerS_left (f : MelAlg) (f₂ : MelCenter) :
    melExpect ((centerS f).val * f₂.val) = melExpect (f * f₂.val) := by
  rw [centerS_val, sub_mul, map_sub, melExpect_mul_iota, f₂.property, mul_zero, sub_zero]

lemma ES_centerS_right (f₁ : MelCenter) (f : MelAlg) :
    melExpect (f₁.val * (centerS f).val) = melExpect (f₁.val * f) := by
  rw [mul_comm, ES_centerS_left, mul_comm]

lemma EA_sandwich_symm (a₁ a₂ : A) (m : B) :
    quartetSymModel.E (symAdj a₁ * ιA m * a₂) = quartetSymModel.E (symAdj a₂ * ιA m * a₁) := by
  rw [← quartetSymE_symAdj, symAdj_mul, symAdj_mul, symAdj_symAdj, symAdj_baseEmbed, mul_assoc]

mutual
  /-- Alternating tail starting in `MelCenter` (or terminating in a base scalar `B`). -/
  inductive TailS where
    | base (b : B)
    | consS (f : MelCenter) (t : TailA)

  /-- Alternating tail starting in `DetCenter` (or terminating in a base scalar `B`). -/
  inductive TailA where
    | base (b : B)
    | consA (a : DetCenter) (t : TailS)
end

/-- Alternating reduced-word monomials for the amalgamated free product. -/
inductive AltMon where
  | base (b : B)
  | consA (a : DetCenter) (t : TailS)
  | consS (f : MelCenter) (t : TailA)

/-- Conversion from `TailS` to `AltMon`. -/
def tailSToAlt : TailS → AltMon
  | .base b => .base b
  | .consS f t => .consS f t

/-- Conversion from `TailA` to `AltMon`. -/
def tailAToAlt : TailA → AltMon
  | .base b => .base b
  | .consA a t => .consA a t

/-- Left `B`-action on `TailS`. -/
def actTailS (b : B) : TailS → TailS
  | .base b₀ => .base (b * b₀)
  | .consS f t => .consS (mulBS b f) t

/-- Left `B`-action on `TailA`. -/
def actTailA (b : B) : TailA → TailA
  | .base b₀ => .base (b * b₀)
  | .consA a t => .consA (mulLeftBA b a) t

/-- Pre-Hilbert algebraic alternating-word vector space `AltMon →₀ ℝ`. -/
abbrev AltVec := AltMon →₀ ℝ

/-- Basis vector for a single alternating monomial. -/
def ket (w : AltMon) : AltVec := Finsupp.single w 1

lemma lhom_ext_ket {M : Type*} [AddCommMonoid M] [Module ℝ M]
    {φ ψ : AltVec →ₗ[ℝ] M} (h : ∀ w : AltMon, φ (ket w) = ψ (ket w)) : φ = ψ :=
  Finsupp.lhom_ext fun w r => by
    rw [show Finsupp.single w r = r • ket w by simp [ket], map_smul, map_smul, h w]

mutual
  /-- `B`-valued inner product on `TailS` with middle weight `m : B`. -/
  def ipTailS (m : B) : TailS → TailS → B
    | .base b₁, .base b₂ => b₁ * m * b₂
    | .consS f₁ t₁, .consS f₂ t₂ =>
        ipTailA (melExpect (f₁.val * melBaseEmbed m * f₂.val)) t₁ t₂
    | _, _ => 0

  /-- `B`-valued inner product on `TailA` with middle weight `m : B`. -/
  def ipTailA (m : B) : TailA → TailA → B
    | .base b₁, .base b₂ => b₁ * m * b₂
    | .consA a₁ t₁, .consA a₂ t₂ =>
        ipTailS (quartetSymModel.E (symAdj a₁.val * ιA m * a₂.val)) t₁ t₂
    | _, _ => 0
end

/-- `B`-valued inner product on `AltMon` with middle weight `m : B`. -/
def ipAltMon (m : B) : AltMon → AltMon → B
  | .base b₁, .base b₂ => b₁ * m * b₂
  | .consA a₁ t₁, .consA a₂ t₂ =>
      ipTailS (quartetSymModel.E (symAdj a₁.val * ιA m * a₂.val)) t₁ t₂
  | .consS f₁ t₁, .consS f₂ t₂ =>
      ipTailA (melExpect (f₁.val * melBaseEmbed m * f₂.val)) t₁ t₂
  | _, _ => 0

mutual
  lemma ipTailS_zero : ∀ t₁ t₂ : TailS, ipTailS 0 t₁ t₂ = 0
    | .base b₁, .base b₂ => by simp [ipTailS]
    | .base _, .consS _ _ => rfl
    | .consS _ _, .base _ => rfl
    | .consS f₁ t₁, .consS f₂ t₂ => by
        simp only [ipTailS, map_zero, mul_zero, zero_mul]
        exact ipTailA_zero t₁ t₂

  lemma ipTailA_zero : ∀ t₁ t₂ : TailA, ipTailA 0 t₁ t₂ = 0
    | .base b₁, .base b₂ => by simp [ipTailA]
    | .base _, .consA _ _ => rfl
    | .consA _ _, .base _ => rfl
    | .consA a₁ t₁, .consA a₂ t₂ => by
        simp only [ipTailA]
        rw [EA_sandwich_zero]
        exact ipTailS_zero t₁ t₂
end

mutual
  lemma ipTailS_add (m₁ m₂ : B) : ∀ t₁ t₂ : TailS,
      ipTailS (m₁ + m₂) t₁ t₂ = ipTailS m₁ t₁ t₂ + ipTailS m₂ t₁ t₂
    | .base b₁, .base b₂ => by simp only [ipTailS]; ring
    | .base _, .consS _ _ => by simp [ipTailS]
    | .consS _ _, .base _ => by simp [ipTailS]
    | .consS f₁ t₁, .consS f₂ t₂ => by
        simp only [ipTailS, map_add, mul_add, add_mul]
        exact ipTailA_add _ _ t₁ t₂

  lemma ipTailA_add (m₁ m₂ : B) : ∀ t₁ t₂ : TailA,
      ipTailA (m₁ + m₂) t₁ t₂ = ipTailA m₁ t₁ t₂ + ipTailA m₂ t₁ t₂
    | .base b₁, .base b₂ => by simp only [ipTailA]; ring
    | .base _, .consA _ _ => by simp [ipTailA]
    | .consA _ _, .base _ => by simp [ipTailA]
    | .consA a₁ t₁, .consA a₂ t₂ => by
        simp only [ipTailA, mul_add, add_mul, map_add]
        exact ipTailS_add _ _ t₁ t₂
end

mutual
  lemma ipTailS_smul (r : ℝ) (m : B) : ∀ t₁ t₂ : TailS,
      ipTailS (r • m) t₁ t₂ = r • ipTailS m t₁ t₂
    | .base b₁, .base b₂ => by simp only [ipTailS, mul_smul_comm, smul_mul_assoc]
    | .base _, .consS _ _ => by simp [ipTailS]
    | .consS _ _, .base _ => by simp [ipTailS]
    | .consS f₁ t₁, .consS f₂ t₂ => by
        simp only [ipTailS, map_smul, mul_smul_comm, smul_mul_assoc]
        exact ipTailA_smul r _ t₁ t₂

  lemma ipTailA_smul (r : ℝ) (m : B) : ∀ t₁ t₂ : TailA,
      ipTailA (r • m) t₁ t₂ = r • ipTailA m t₁ t₂
    | .base b₁, .base b₂ => by simp only [ipTailA, mul_smul_comm, smul_mul_assoc]
    | .base _, .consA _ _ => by simp [ipTailA]
    | .consA _ _, .base _ => by simp [ipTailA]
    | .consA a₁ t₁, .consA a₂ t₂ => by
        simp only [ipTailA, mul_smul_comm, smul_mul_assoc, map_smul]
        exact ipTailS_smul r _ t₁ t₂
end

mutual
  lemma ipTailS_symm (m : B) : ∀ t₁ t₂ : TailS, ipTailS m t₁ t₂ = ipTailS m t₂ t₁
    | .base b₁, .base b₂ => by simp only [ipTailS]; ring
    | .base _, .consS _ _ => rfl
    | .consS _ _, .base _ => rfl
    | .consS f₁ t₁, .consS f₂ t₂ => by
        simp only [ipTailS]
        have h : f₁.val * melBaseEmbed m * f₂.val = f₂.val * melBaseEmbed m * f₁.val := by ring
        rw [h]
        exact ipTailA_symm _ t₁ t₂

  lemma ipTailA_symm (m : B) : ∀ t₁ t₂ : TailA, ipTailA m t₁ t₂ = ipTailA m t₂ t₁
    | .base b₁, .base b₂ => by simp only [ipTailA]; ring
    | .base _, .consA _ _ => rfl
    | .consA _ _, .base _ => rfl
    | .consA a₁ t₁, .consA a₂ t₂ => by
        simp only [ipTailA]
        rw [EA_sandwich_symm]
        exact ipTailS_symm _ t₁ t₂
end

lemma ipAltMon_symm (m : B) (w₁ w₂ : AltMon) :
    ipAltMon m w₁ w₂ = ipAltMon m w₂ w₁ := by
  rcases w₁ with b₁ | ⟨a₁, t₁⟩ | ⟨f₁, t₁⟩ <;> rcases w₂ with b₂ | ⟨a₂, t₂⟩ | ⟨f₂, t₂⟩ <;>
    simp only [ipAltMon]
  · ring
  · rw [EA_sandwich_symm]
    exact ipTailS_symm _ _ _
  · rw [show f₁.val * melBaseEmbed m * f₂.val = f₂.val * melBaseEmbed m * f₁.val by ring]
    exact ipTailA_symm _ _ _

lemma ipAltMon_tailSToAlt (m : B) (t₁ t₂ : TailS) :
    ipAltMon m (tailSToAlt t₁) (tailSToAlt t₂) = ipTailS m t₁ t₂ := by
  cases t₁ <;> cases t₂ <;> rfl

lemma ipAltMon_tailAToAlt (m : B) (t₁ t₂ : TailA) :
    ipAltMon m (tailAToAlt t₁) (tailAToAlt t₂) = ipTailA m t₁ t₂ := by
  cases t₁ <;> cases t₂ <;> rfl

lemma ipTailS_actTailS_left (m b : B) (t₁ t₂ : TailS) :
    ipTailS m (actTailS b t₁) t₂ = ipTailS (b * m) t₁ t₂ := by
  cases t₁ <;> cases t₂ <;> simp only [actTailS, ipTailS]
  · ring
  · rename_i f₁ t₁ f₂ t₂
    have h : (mulBS b f₁).val * melBaseEmbed m * f₂.val =
        f₁.val * melBaseEmbed (b * m) * f₂.val := by
      change melBaseEmbed b * f₁.val * melBaseEmbed m * f₂.val = _
      rw [map_mul]
      ring
    rw [h]

lemma ipTailA_actTailA_left (m b : B) (t₁ t₂ : TailA) :
    ipTailA m (actTailA b t₁) t₂ = ipTailA (b * m) t₁ t₂ := by
  cases t₁ <;> cases t₂ <;> simp only [actTailA, ipTailA]
  · ring
  · rename_i a₁ t₁ a₂ t₂
    have h : symAdj (mulLeftBA b a₁).val * ιA m * a₂.val =
        symAdj a₁.val * ιA (b * m) * a₂.val := by
      change symAdj (ιA b * a₁.val) * ιA m * a₂.val = _
      rw [symAdj_mul, symAdj_baseEmbed, ιA_mul]
      simp only [mul_assoc]
    rw [h]

/-- Bilinear `B`-valued pairing on `AltVec`. -/
def bip (m : B) : AltVec →ₗ[ℝ] AltVec →ₗ[ℝ] B :=
  Finsupp.lift (AltVec →ₗ[ℝ] B) ℝ AltMon fun w₁ =>
    Finsupp.lift B ℝ AltMon fun w₂ => ipAltMon m w₁ w₂

@[simp] lemma bip_ket (m : B) (w₁ w₂ : AltMon) :
    bip m (ket w₁) (ket w₂) = ipAltMon m w₁ w₂ := by
  simp [bip, ket]

lemma bip_symm (m : B) (x y : AltVec) : bip m x y = bip m y x := by
  have h : ∀ w₁ w₂ : AltMon, bip m (ket w₁) (ket w₂) = bip m (ket w₂) (ket w₁) := fun w₁ w₂ => by
    simp [ipAltMon_symm]
  have h1 : ∀ w₁ : AltMon, bip m (ket w₁) =
      (bip m).flip (ket w₁) := fun w₁ => lhom_ext_ket fun w₂ => h w₁ w₂
  exact DFunLike.congr_fun (DFunLike.congr_fun (lhom_ext_ket h1) x) y

/-- Scalar pre-inner product `pairV x y = quartetTau (bip 1 x y)` on `AltVec`. -/
def pairV : AltVec →ₗ[ℝ] AltVec →ₗ[ℝ] ℝ where
  toFun x := quartetTau.toLinearMap.comp (bip 1 x)
  map_add' x y := by ext z; simp
  map_smul' r x := by ext z; simp

lemma pairV_apply (x y : AltVec) : pairV x y = quartetTau (bip 1 x y) := rfl

lemma pairV_symm (x y : AltVec) : pairV x y = pairV y x := by
  rw [pairV_apply, pairV_apply, bip_symm]

mutual
  def tailSLen : TailS → ℕ
    | .base _ => 0
    | .consS _ t => tailALen t + 1

  def tailALen : TailA → ℕ
    | .base _ => 0
    | .consA _ t => tailSLen t + 1
end

set_option synthInstance.maxHeartbeats 200000 in -- instance search on the subalgebra `A`
lemma ipTailS_ipTailA_pos :
    ∀ n : ℕ,
      (∀ (K : ℕ) (M : Fin K → Fin K → B), BMatrixPos K M →
        ∀ (t : Fin K → TailS), (∀ p, tailSLen (t p) ≤ n) →
          ∀ s : Base, 0 ≤ ∑ p, ∑ q, ipTailS (M p q) (t p) (t q) s) ∧
      (∀ (K : ℕ) (M : Fin K → Fin K → B), BMatrixPos K M →
        ∀ (t : Fin K → TailA), (∀ p, tailALen (t p) ≤ n) →
          ∀ s : Base, 0 ≤ ∑ p, ∑ q, ipTailA (M p q) (t p) (t q) s) := by
  intro n
  induction n with
  | zero =>
    constructor
    · intro K M hM t ht s
      let c : Fin K → ℝ := fun p => match t p with | .base b => b s | .consS _ _ => 0
      have hrew : (∑ p, ∑ q, ipTailS (M p q) (t p) (t q) s) =
          ∑ p, ∑ q, c p * M p q s * c q := by
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        cases hp : t p with
        | base b₁ =>
          cases hq : t q with
          | base b₂ => simp [ipTailS, c, hp, hq]
          | consS _ u => have := ht q; rw [hq] at this; simp [tailSLen] at this
        | consS _ u => have := ht p; rw [hp] at this; simp [tailSLen] at this
      rw [hrew]
      exact hM.2 s c
    · intro K M hM t ht s
      let c : Fin K → ℝ := fun p => match t p with | .base b => b s | .consA _ _ => 0
      have hrew : (∑ p, ∑ q, ipTailA (M p q) (t p) (t q) s) =
          ∑ p, ∑ q, c p * M p q s * c q := by
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        cases hp : t p with
        | base b₁ =>
          cases hq : t q with
          | base b₂ => simp [ipTailA, c, hp, hq]
          | consA _ u => have := ht q; rw [hq] at this; simp [tailALen] at this
        | consA _ u => have := ht p; rw [hp] at this; simp [tailALen] at this
      rw [hrew]
      exact hM.2 s c
  | succ m ih =>
    constructor
    · intro K M hM t ht s
      let c : Fin K → ℝ := fun p => match t p with | .base b => b s | .consS _ _ => 0
      let f : Fin K → MelAlg := fun p => match t p with | .base _ => 0 | .consS g _ => g.val
      let t' : Fin K → TailA := fun p => match t p with | .base _ => .base 0 | .consS _ u => u
      let M' : Fin K → Fin K → B := fun p q => melExpect (f p * melBaseEmbed (M p q) * f q)
      have hM' : BMatrixPos K M' := melExpect_cp hM f
      have ht' : ∀ p, tailALen (t' p) ≤ m := fun p => by
        cases hp : t p with
        | base _ => simp [t', hp, tailALen]
        | consS g u =>
          have hlen := ht p
          rw [hp] at hlen
          simp only [tailSLen] at hlen
          simp only [t', hp]
          omega
      have hsplit : (∑ p, ∑ q, ipTailS (M p q) (t p) (t q) s) =
          (∑ p, ∑ q, c p * M p q s * c q) +
            ∑ p, ∑ q, ipTailA (M' p q) (t' p) (t' q) s := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q _ => ?_
        cases hp : t p with
        | base b₁ =>
          cases hq : t q with
          | base b₂ =>
            have h0 : M' p q = 0 := by simp [M', f, hp]
            simp [ipTailS, c, h0, ipTailA_zero, hp, hq]
          | consS g₂ u₂ =>
            have h0 : M' p q = 0 := by simp [M', f, hp]
            simp [ipTailS, c, h0, ipTailA_zero, hp, hq]
        | consS g₁ u₁ =>
          cases hq : t q with
          | base b₂ =>
            have h0 : M' p q = 0 := by simp [M', f, hq]
            simp [ipTailS, c, h0, ipTailA_zero, hp, hq]
          | consS g₂ u₂ =>
            simp [ipTailS, c, M', f, t', hp, hq]
      rw [hsplit]
      exact add_nonneg (hM.2 s c) (ih.2 K M' hM' t' ht' s)
    · intro K M hM t ht s
      let c : Fin K → ℝ := fun p => match t p with | .base b => b s | .consA _ _ => 0
      let a : Fin K → A := fun p => match t p with | .base _ => 0 | .consA u _ => u.val
      let t' : Fin K → TailS := fun p => match t p with | .base _ => .base 0 | .consA _ u => u
      let M' : Fin K → Fin K → B := fun p q =>
        quartetSymModel.E (symAdj (a p) * ιA (M p q) * a q)
      have hM' : BMatrixPos K M' := quartetSymE_cp hM a
      have ht' : ∀ p, tailSLen (t' p) ≤ m := fun p => by
        cases hp : t p with
        | base _ => simp [t', hp, tailSLen]
        | consA u v =>
          have hlen := ht p
          rw [hp] at hlen
          simp only [tailALen] at hlen
          simp only [t', hp]
          omega
      have hsplit : (∑ p, ∑ q, ipTailA (M p q) (t p) (t q) s) =
          (∑ p, ∑ q, c p * M p q s * c q) +
            ∑ p, ∑ q, ipTailS (M' p q) (t' p) (t' q) s := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q _ => ?_
        cases hp : t p with
        | base b₁ =>
          cases hq : t q with
          | base b₂ =>
            have h0 : M' p q = 0 := by simp [M', a, hp]
            simp [ipTailA, c, h0, ipTailS_zero, hp, hq]
          | consA u₂ v₂ =>
            have h0 : M' p q = 0 := by simp [M', a, hp]
            simp [ipTailA, c, h0, ipTailS_zero, hp, hq]
        | consA u₁ v₁ =>
          cases hq : t q with
          | base b₂ =>
            have h0 : M' p q = 0 := by simp [M', a, hq]
            simp [ipTailA, c, h0, ipTailS_zero, hp, hq]
          | consA u₂ v₂ =>
            simp only [ipTailA, c, M', a, t', hp, hq, zero_mul, mul_zero, zero_add]
      rw [hsplit]
      exact add_nonneg (hM.2 s c) (ih.1 K M' hM' t' ht' s)

lemma ipTailS_pos {K : ℕ} {M : Fin K → Fin K → B} (hM : BMatrixPos K M)
    (t : Fin K → TailS) (s : Base) :
    0 ≤ ∑ p, ∑ q, ipTailS (M p q) (t p) (t q) s := by
  let n : ℕ := Finset.univ.sup (fun p => tailSLen (t p))
  exact (ipTailS_ipTailA_pos n).1 K M hM t
    (fun p => Finset.le_sup (f := fun p => tailSLen (t p)) (Finset.mem_univ p)) s

lemma ipTailA_pos {K : ℕ} {M : Fin K → Fin K → B} (hM : BMatrixPos K M)
    (t : Fin K → TailA) (s : Base) :
    0 ≤ ∑ p, ∑ q, ipTailA (M p q) (t p) (t q) s := by
  let n : ℕ := Finset.univ.sup (fun p => tailALen (t p))
  exact (ipTailS_ipTailA_pos n).2 K M hM t
    (fun p => Finset.le_sup (f := fun p => tailALen (t p)) (Finset.mem_univ p)) s

set_option synthInstance.maxHeartbeats 200000 in -- instance search on the subalgebra `A`
lemma bip_self_nonneg (x : AltVec) (s : Base) : 0 ≤ bip 1 x x s := by
  classical
  let K : ℕ := Fintype.card x.support
  let e : Fin K ≃ x.support := (Fintype.equivFin x.support).symm
  let w : Fin K → AltMon := fun p => (e p).val
  let c : Fin K → ℝ := fun p => x (w p)
  have hsum : bip 1 x x = ∑ p : Fin K, ∑ q : Fin K, (c p * c q) • ipAltMon 1 (w p) (w q) := by
    have h1 : bip 1 x x =
        x.sum fun w₁ r₁ => x.sum fun w₂ r₂ => (r₁ * r₂) • ipAltMon 1 w₁ w₂ := by
      simp only [bip, Finsupp.lift_apply, Finsupp.sum, LinearMap.sum_apply,
        LinearMap.smul_apply, Finset.smul_sum, smul_smul]
    have hre : ∀ F : AltMon → B, ∑ v ∈ x.support, F v = ∑ p : Fin K, F (w p) := fun F => by
      rw [← Finset.sum_coe_sort x.support F, ← Equiv.sum_comp e]
    rw [h1]
    simp only [Finsupp.sum, hre]
    rfl
  rw [hsum]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul]
  let c0 : Fin K → ℝ := fun p => match w p with | .base b => c p * b s | _ => 0
  let a : Fin K → A := fun p => match w p with | .consA u _ => c p • u.val | _ => 0
  let tS : Fin K → TailS := fun p => match w p with | .consA _ t => t | _ => .base 0
  let f : Fin K → MelAlg := fun p => match w p with | .consS g _ => c p • g.val | _ => 0
  let tA : Fin K → TailA := fun p => match w p with | .consS _ t => t | _ => .base 0
  let MA : Fin K → Fin K → B := fun p q => quartetSymModel.E (symAdj (a p) * ιA 1 * a q)
  let MS : Fin K → Fin K → B := fun p q => melExpect (f p * melBaseEmbed 1 * f q)
  have hM1 : BMatrixPos K (fun _ _ => (1 : B)) := ⟨fun _ _ => rfl, fun s' d => by
    have : (∑ p, ∑ q, d p * (1 : B) s' * d q) = (∑ p, d p) ^ 2 := by
      rw [sq, Finset.sum_mul_sum]
      simp
    rw [this]
    exact sq_nonneg _⟩
  have hMA : BMatrixPos K MA := quartetSymE_cp hM1 a
  have hMS : BMatrixPos K MS := melExpect_cp hM1 f
  have hsplit : (∑ p, ∑ q, c p * c q * ipAltMon 1 (w p) (w q) s) =
      (∑ p, c0 p) ^ 2 +
      (∑ p, ∑ q, ipTailS (MA p q) (tS p) (tS q) s) +
      (∑ p, ∑ q, ipTailA (MS p q) (tA p) (tA q) s) := by
    have hsq : (∑ p, c0 p) ^ 2 = ∑ p, ∑ q, c0 p * c0 q := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => Finset.mul_sum ..
    rw [hsq, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    cases hp : w p with
    | base b₁ =>
      cases hq : w q with
      | base b₂ =>
        have hA0 : MA p q = 0 := by simp [MA, a, hp]
        have hS0 : MS p q = 0 := by simp [MS, f, hp]
        simp only [ipAltMon, c0, hA0, hS0, ipTailS_zero, ipTailA_zero, FunLike.coe_zero,
          Pi.zero_apply, FunLike.coe_mul, Pi.mul_apply, mul_one, add_zero, hp, hq]
        ring
      | consA _ _ =>
        have hA0 : MA p q = 0 := by simp [MA, a, hp]
        have hS0 : MS p q = 0 := by simp [MS, f, hp]
        simp [ipAltMon, c0, hA0, hS0, ipTailS_zero, ipTailA_zero, hp, hq]
      | consS _ _ =>
        have hA0 : MA p q = 0 := by simp [MA, a, hp]
        have hS0 : MS p q = 0 := by simp [MS, f, hp]
        simp [ipAltMon, c0, hA0, hS0, ipTailS_zero, ipTailA_zero, hp, hq]
    | consA u₁ v₁ =>
      cases hq : w q with
      | base _ =>
        have hA0 : MA p q = 0 := by simp [MA, a, hq]
        have hS0 : MS p q = 0 := by simp [MS, f, hp]
        simp [ipAltMon, c0, hA0, hS0, ipTailS_zero, ipTailA_zero, hp, hq]
      | consA u₂ v₂ =>
        have hS0 : MS p q = 0 := by simp [MS, f, hp]
        have hMAeq : MA p q = (c p * c q) • quartetSymModel.E (symAdj u₁.val * ιA 1 * u₂.val) := by
          simp only [MA, a, hp, hq, symAdj_smul, smul_mul_assoc, mul_smul_comm, map_smul, smul_smul]
          rw [mul_comm (c q) (c p)]
        simp only [ipAltMon, c0, hS0, ipTailA_zero, hMAeq, ipTailS_smul, tS, hp, hq,
          FunLike.coe_zero, Pi.zero_apply, FunLike.coe_smul, Pi.smul_apply,
          smul_eq_mul, mul_zero, zero_add, add_zero]
      | consS _ _ =>
        have hA0 : MA p q = 0 := by simp [MA, a, hq]
        have hS0 : MS p q = 0 := by simp [MS, f, hp]
        simp [ipAltMon, c0, hA0, hS0, ipTailS_zero, ipTailA_zero, hp, hq]
    | consS g₁ v₁ =>
      cases hq : w q with
      | base _ =>
        have hA0 : MA p q = 0 := by simp [MA, a, hp]
        have hS0 : MS p q = 0 := by simp [MS, f, hq]
        simp [ipAltMon, c0, hA0, hS0, ipTailS_zero, ipTailA_zero, hp, hq]
      | consA _ _ =>
        have hA0 : MA p q = 0 := by simp [MA, a, hp]
        have hS0 : MS p q = 0 := by simp [MS, f, hq]
        simp [ipAltMon, c0, hA0, hS0, ipTailS_zero, ipTailA_zero, hp, hq]
      | consS g₂ v₂ =>
        have hA0 : MA p q = 0 := by simp [MA, a, hp]
        have hMSeq : MS p q = (c p * c q) • melExpect (g₁.val * melBaseEmbed 1 * g₂.val) := by
          simp only [MS, f, hp, hq, smul_mul_assoc, mul_smul_comm, map_smul, smul_smul]
          rw [mul_comm (c q) (c p)]
        simp only [ipAltMon, c0, hA0, ipTailS_zero, hMSeq, ipTailA_smul, tA, hp, hq,
          FunLike.coe_zero, Pi.zero_apply, FunLike.coe_smul, Pi.smul_apply,
          smul_eq_mul, mul_zero, zero_add, add_zero]
  rw [hsplit]
  exact add_nonneg (add_nonneg (sq_nonneg _) (ipTailS_pos hMA tS s)) (ipTailA_pos hMS tA s)

/-- Positive semidefiniteness of the scalar pairing `pairV` on `AltVec`. -/
theorem pairV_nonneg (x : AltVec) : 0 ≤ pairV x x :=
  quartetTau_pos (bip 1 x x) (bip_self_nonneg x)

/-- Equivalence modulo the radical of `bip 1`. -/
def EquivV (u v : AltVec) : Prop := ∀ w : AltMon, bip 1 u (ket w) = bip 1 v (ket w)

lemma equivV_refl (u : AltVec) : EquivV u u := fun _ => rfl

lemma equivV_symm {u v : AltVec} (h : EquivV u v) : EquivV v u :=
  fun w => (h w).symm

lemma equivV_trans {u v z : AltVec} (h1 : EquivV u v) (h2 : EquivV v z) : EquivV u z :=
  fun w => (h1 w).trans (h2 w)

lemma equivV_add {u₁ u₂ v₁ v₂ : AltVec} (h1 : EquivV u₁ v₁) (h2 : EquivV u₂ v₂) :
    EquivV (u₁ + u₂) (v₁ + v₂) := fun w => by
  simp only [map_add, LinearMap.add_apply, h1 w, h2 w]

lemma equivV_smul (r : ℝ) {u v : AltVec} (h : EquivV u v) :
    EquivV (r • u) (r • v) := fun w => by
  simp only [map_smul, LinearMap.smul_apply, h w]

lemma equivV_imp_pairV {u v : AltVec} (h : EquivV u v) (y : AltVec) :
    pairV u y = pairV v y := by
  have hb : bip 1 u = bip 1 v := lhom_ext_ket h
  rw [pairV_apply, pairV_apply, hb]

lemma equivV_base_zero : EquivV (ket (.base 0)) 0 := fun w => by
  rw [map_zero, LinearMap.zero_apply, bip_ket]
  cases w <;> simp [ipAltMon]

lemma equivV_base_add (b₁ b₂ : B) :
    EquivV (ket (.base (b₁ + b₂))) (ket (.base b₁) + ket (.base b₂)) := fun w => by
  rw [map_add, LinearMap.add_apply, bip_ket, bip_ket, bip_ket]
  cases w <;> simp only [ipAltMon, add_zero]
  ring

lemma equivV_base_smul (r : ℝ) (b : B) :
    EquivV (ket (.base (r • b))) (r • ket (.base b)) := fun w => by
  rw [(bip 1).map_smul, LinearMap.smul_apply, bip_ket, bip_ket]
  cases w <;> simp [ipAltMon]

set_option synthInstance.maxHeartbeats 200000 in -- instance search on the subalgebra `A`
lemma equivV_consA_zero (t : TailS) :
    EquivV (ket (.consA ⟨0, ContinuousLinearMap.map_zero _⟩ t)) 0 := fun w => by
  rw [map_zero, LinearMap.zero_apply, bip_ket]
  cases w <;> simp [ipAltMon, ipTailS_zero]

lemma equivV_consA_add (a₁ a₂ : DetCenter) (t : TailS) :
    EquivV (ket (.consA ⟨a₁.val + a₂.val, by rw [EA_add, a₁.property, a₂.property, add_zero]⟩ t))
      (ket (.consA a₁ t) + ket (.consA a₂ t)) := fun w => by
  rw [(bip 1).map_add, LinearMap.add_apply, bip_ket, bip_ket, bip_ket]
  cases w <;> simp only [ipAltMon, add_zero, symAdj_add, add_mul, map_add, ipTailS_add]

lemma equivV_consA_smul (r : ℝ) (a : DetCenter) (t : TailS) :
    EquivV (ket (.consA ⟨r • a.val, by rw [EA_smul, a.property, smul_zero]⟩ t))
      (r • ket (.consA a t)) := fun w => by
  rw [(bip 1).map_smul, LinearMap.smul_apply, bip_ket, bip_ket]
  cases w <;> simp [ipAltMon, symAdj_smul, map_smul, ipTailS_smul]

lemma equivV_consS_zero (t : TailA) :
    EquivV (ket (.consS ⟨0, ContinuousLinearMap.map_zero _⟩ t)) 0 := fun w => by
  rw [map_zero, LinearMap.zero_apply, bip_ket]
  cases w <;> simp [ipAltMon, ipTailA_zero]

lemma equivV_consS_add (f₁ f₂ : MelCenter) (t : TailA) :
    EquivV (ket (.consS ⟨f₁.val + f₂.val, by rw [map_add, f₁.property, f₂.property, add_zero]⟩ t))
      (ket (.consS f₁ t) + ket (.consS f₂ t)) := fun w => by
  rw [(bip 1).map_add, LinearMap.add_apply, bip_ket, bip_ket, bip_ket]
  cases w <;> simp only [ipAltMon, add_zero, add_mul, map_add, ipTailA_add]

lemma equivV_consS_smul (r : ℝ) (f : MelCenter) (t : TailA) :
    EquivV (ket (.consS ⟨r • f.val, by rw [map_smul, f.property, smul_zero]⟩ t))
      (r • ket (.consS f t)) := fun w => by
  rw [(bip 1).map_smul, LinearMap.smul_apply, bip_ket, bip_ket]
  cases w <;> simp [ipAltMon, map_smul, ipTailA_smul]

lemma equivV_consA_balance (a : DetCenter) (b : B) (t : TailS) :
    EquivV (ket (.consA (mulRightBA a b) t)) (ket (.consA a (actTailS b t))) := fun w => by
  rw [bip_ket, bip_ket]
  cases w with
  | base _ => rfl
  | consS _ _ => rfl
  | consA a₂ t₂ =>
    simp only [ipAltMon, mulRightBA, symAdj_mul, symAdj_baseEmbed, mul_assoc, EA_mul_left,
      ipTailS_actTailS_left]

lemma equivV_consS_balance (f : MelCenter) (b : B) (t : TailA) :
    EquivV (ket (.consS (mulBS b f) t)) (ket (.consS f (actTailA b t))) := fun w => by
  rw [bip_ket, bip_ket]
  cases w with
  | base _ => rfl
  | consA _ _ => rfl
  | consS f₂ t₂ =>
    simp only [ipAltMon, mulBS, mul_assoc, melExpect_mul_iota, ipTailA_actTailA_left]

/-- Left action of `a : A` on alternating monomials. -/
def lambdaAMon (a : A) : AltMon → AltVec
  | .base b =>
      ket (.base (quartetSymModel.E a * b)) + ket (.consA (mulRightBA (centerA a) b) (.base 1))
  | .consS f t =>
      ket (.consS (mulBS (quartetSymModel.E a) f) t) + ket (.consA (centerA a) (.consS f t))
  | .consA a' t =>
      ket (.consA (centerA (a * a'.val)) t) +
        ket (tailSToAlt (actTailS (quartetSymModel.E (a * a'.val)) t))

lemma lambdaAMon_base (a : A) (b : B) : lambdaAMon a (.base b) =
    ket (.base (quartetSymModel.E a * b)) + ket (.consA (mulRightBA (centerA a) b) (.base 1)) :=
  rfl

lemma lambdaAMon_consS (a : A) (f : MelCenter) (t : TailA) :
    lambdaAMon a (.consS f t) =
      ket (.consS (mulBS (quartetSymModel.E a) f) t) + ket (.consA (centerA a) (.consS f t)) :=
  rfl

lemma lambdaAMon_consA (a : A) (a' : DetCenter) (t : TailS) :
    lambdaAMon a (.consA a' t) = ket (.consA (centerA (a * a'.val)) t) +
      ket (tailSToAlt (actTailS (quartetSymModel.E (a * a'.val)) t)) :=
  rfl

/-- Left action of `a : A` as an `ℝ`-linear endomorphism of `AltVec`. -/
def lambdaA (a : A) : AltVec →ₗ[ℝ] AltVec :=
  Finsupp.lift AltVec ℝ AltMon (lambdaAMon a)

/-- Left action of `f : MelAlg` on alternating monomials. -/
def lambdaSMon (f : MelAlg) : AltMon → AltVec
  | .base b =>
      ket (.base (melExpect f * b)) + ket (.consS (mulBS b (centerS f)) (.base 1))
  | .consA a t =>
      ket (.consA (mulLeftBA (melExpect f) a) t) + ket (.consS (centerS f) (.consA a t))
  | .consS f' t =>
      ket (.consS (centerS (f * f'.val)) t) +
        ket (tailAToAlt (actTailA (melExpect (f * f'.val)) t))

lemma lambdaSMon_base (f : MelAlg) (b : B) : lambdaSMon f (.base b) =
    ket (.base (melExpect f * b)) + ket (.consS (mulBS b (centerS f)) (.base 1)) :=
  rfl

lemma lambdaSMon_consA (f : MelAlg) (a : DetCenter) (t : TailS) :
    lambdaSMon f (.consA a t) =
      ket (.consA (mulLeftBA (melExpect f) a) t) + ket (.consS (centerS f) (.consA a t)) :=
  rfl

lemma lambdaSMon_consS (f : MelAlg) (f' : MelCenter) (t : TailA) :
    lambdaSMon f (.consS f' t) = ket (.consS (centerS (f * f'.val)) t) +
      ket (tailAToAlt (actTailA (melExpect (f * f'.val)) t)) :=
  rfl

/-- Left action of `f : MelAlg` as an `ℝ`-linear endomorphism of `AltVec`. -/
def lambdaS (f : MelAlg) : AltVec →ₗ[ℝ] AltVec :=
  Finsupp.lift AltVec ℝ AltMon (lambdaSMon f)

@[simp] lemma lambdaA_ket (a : A) (w : AltMon) :
    lambdaA a (ket w) = lambdaAMon a w := by
  simp [lambdaA, ket]

@[simp] lemma lambdaS_ket (f : MelAlg) (w : AltMon) :
    lambdaS f (ket w) = lambdaSMon f w := by
  simp [lambdaS, ket]

set_option maxHeartbeats 1000000 in -- nine-way case split over alternating words
lemma bip_lambdaA_adjoint_ket (a : A) (w₁ w₂ : AltMon) :
    bip 1 (lambdaA a (ket w₁)) (ket w₂) = bip 1 (ket w₁) (lambdaA (symAdj a) (ket w₂)) := by
  rw [lambdaA_ket, lambdaA_ket]
  cases w₁ with
  | base b₁ =>
    cases w₂ with
    | base b₂ =>
      simp only [lambdaAMon_base, map_add, LinearMap.add_apply, bip_ket, ipAltMon,
        quartetSymE_symAdj,
        add_zero]
      ring
    | consA a₂ t₂ =>
      simp only [lambdaAMon_base, lambdaAMon_consA, map_add, LinearMap.add_apply, bip_ket]
      cases t₂ with
      | base b₂ =>
        simp only [tailSToAlt, actTailS, ipAltMon, ipTailS, mulRightBA, symAdj_mul,
          symAdj_baseEmbed, ιA_one, mul_one, mul_assoc, EA_mul_left, EA_symAdj_centerA_left,
          zero_add]
        ring
      | consS f₂ t₂' =>
        simp [tailSToAlt, actTailS, ipAltMon, ipTailS]
    | consS f₂ t₂ =>
      simp [lambdaAMon_base, lambdaAMon_consS, ipAltMon]
  | consA a₁ t₁ =>
    cases w₂ with
    | base b₂ =>
      simp only [lambdaAMon_base, lambdaAMon_consA, map_add, LinearMap.add_apply, bip_ket]
      cases t₁ with
      | base b₁ =>
        simp only [tailSToAlt, actTailS, ipAltMon, ipTailS, mulRightBA, ιA_one, mul_one,
          zero_add]
        have hE : quartetSymModel.E (symAdj a₁.val * symAdj a) =
            quartetSymModel.E (a * a₁.val) := by
          rw [← quartetSymE_symAdj, symAdj_mul, symAdj_symAdj, symAdj_symAdj]
        rw [← mul_assoc, EA_mul_right, EA_symAdj_centerA_right, hE]
        ring
      | consS f₁ t₁' =>
        simp [tailSToAlt, actTailS, ipAltMon, ipTailS]
    | consA a₂ t₂ =>
      simp only [lambdaAMon_consA, map_add, LinearMap.add_apply, bip_ket]
      have h1 : ipAltMon 1 (tailSToAlt (actTailS (quartetSymModel.E (a * a₁.val)) t₁))
          (.consA a₂ t₂) = 0 := by cases t₁ <;> rfl
      have h2 : ipAltMon 1 (.consA a₁ t₁)
          (tailSToAlt (actTailS (quartetSymModel.E (symAdj a * a₂.val)) t₂)) = 0 := by
        cases t₂ <;> rfl
      rw [h1, h2, add_zero, add_zero]
      simp only [ipAltMon, ιA_one, mul_one, EA_symAdj_centerA_left, EA_symAdj_centerA_right,
        symAdj_mul, mul_assoc]
    | consS f₂ t₂ =>
      simp only [lambdaAMon_consS, lambdaAMon_consA, map_add, LinearMap.add_apply, bip_ket]
      cases t₁ with
      | base b₁ =>
        simp [tailSToAlt, actTailS, ipAltMon, ipTailS]
      | consS f₁ t₁' =>
        simp only [tailSToAlt, actTailS, ipAltMon, ipTailS, mulBS, ιA_one, mul_one,
          EA_symAdj_centerA_right, zero_add, map_one, mul_one, mul_assoc,
          melExpect_mul_iota]
        have hE : quartetSymModel.E (symAdj a₁.val * symAdj a) =
            quartetSymModel.E (a * a₁.val) := by
          rw [← quartetSymE_symAdj, symAdj_mul, symAdj_symAdj, symAdj_symAdj]
        rw [hE]
        congr 1
        have hcomm : f₁.val * (melBaseEmbed (quartetSymModel.E (a * a₁.val)) * f₂.val) =
            melBaseEmbed (quartetSymModel.E (a * a₁.val)) * (f₁.val * f₂.val) := by ring
        rw [hcomm, melExpect_mul_iota]
  | consS f₁ t₁ =>
    cases w₂ with
    | base b₂ =>
      simp [lambdaAMon_base, lambdaAMon_consS, ipAltMon]
    | consA a₂ t₂ =>
      simp only [lambdaAMon_consS, lambdaAMon_consA, map_add, LinearMap.add_apply, bip_ket]
      cases t₂ with
      | base b₂ =>
        simp [tailSToAlt, actTailS, ipAltMon, ipTailS]
      | consS f₂ t₂' =>
        simp only [tailSToAlt, actTailS, ipAltMon, ipTailS, mulBS, ιA_one, mul_one,
          EA_symAdj_centerA_left, zero_add, map_one, mul_one]
        congr 1
        have h1 : f₁.val * melBaseEmbed (quartetSymModel.E (symAdj a * a₂.val)) * f₂.val =
            melBaseEmbed (quartetSymModel.E (symAdj a * a₂.val)) * (f₁.val * f₂.val) := by ring
        have h2 : f₁.val * (melBaseEmbed (quartetSymModel.E (symAdj a * a₂.val)) * f₂.val) =
            melBaseEmbed (quartetSymModel.E (symAdj a * a₂.val)) * (f₁.val * f₂.val) := by ring
        rw [h1, h2]
    | consS f₂ t₂ =>
      simp only [lambdaAMon_consS, map_add, LinearMap.add_apply, bip_ket, ipAltMon, mulBS,
        quartetSymE_symAdj, map_one, mul_one, add_zero]
      rw [show melBaseEmbed (quartetSymModel.E a) * f₁.val * f₂.val =
        f₁.val * (melBaseEmbed (quartetSymModel.E a) * f₂.val) by ring]

lemma bip_lambdaA_adjoint (a : A) (x y : AltVec) :
    bip 1 (lambdaA a x) y = bip 1 x (lambdaA (symAdj a) y) := by
  have h1 : ∀ w₁ : AltMon, bip 1 (lambdaA a (ket w₁)) =
      (bip 1 (ket w₁)).comp (lambdaA (symAdj a)) :=
    fun w₁ => lhom_ext_ket fun w₂ => bip_lambdaA_adjoint_ket a w₁ w₂
  exact DFunLike.congr_fun (DFunLike.congr_fun (lhom_ext_ket (φ := (bip 1).comp (lambdaA a))
    (ψ := (bip 1).compl₂ (lambdaA (symAdj a))) h1) x) y

lemma bip_lambdaS_adjoint_ket (f : MelAlg) (w₁ w₂ : AltMon) :
    bip 1 (lambdaS f (ket w₁)) (ket w₂) = bip 1 (ket w₁) (lambdaS f (ket w₂)) := by
  rw [lambdaS_ket, lambdaS_ket]
  cases w₁ with
  | base b₁ =>
    cases w₂ with
    | base b₂ =>
      simp only [lambdaSMon_base, map_add, LinearMap.add_apply, bip_ket, ipAltMon, add_zero]
      ring
    | consA a₂ t₂ =>
      simp [lambdaSMon_base, lambdaSMon_consA, ipAltMon]
    | consS f₂ t₂ =>
      simp only [lambdaSMon_base, lambdaSMon_consS, map_add, LinearMap.add_apply, bip_ket]
      cases t₂ with
      | base b₂ =>
        simp only [tailAToAlt, actTailA, ipAltMon, ipTailA, mulBS, map_one, mul_one,
          mul_assoc, melExpect_mul_iota, ES_centerS_left, zero_add]
        ring
      | consA a₂ t₂' =>
        simp [tailAToAlt, actTailA, ipAltMon, ipTailA]
  | consA a₁ t₁ =>
    cases w₂ with
    | base b₂ =>
      simp [lambdaSMon_base, lambdaSMon_consA, ipAltMon]
    | consA a₂ t₂ =>
      simp only [lambdaSMon_consA, map_add, LinearMap.add_apply, bip_ket, ipAltMon, mulLeftBA,
        symAdj_mul, symAdj_baseEmbed, ιA_one, mul_one, add_zero, mul_assoc]
    | consS f₂ t₂ =>
      simp only [lambdaSMon_consS, lambdaSMon_consA, map_add, LinearMap.add_apply, bip_ket]
      cases t₂ with
      | base b₂ =>
        simp [tailAToAlt, actTailA, ipAltMon, ipTailA]
      | consA a₂ t₂' =>
        simp only [tailAToAlt, actTailA, ipAltMon, ipTailA, mulLeftBA, map_one, mul_one,
          ES_centerS_left, zero_add, mul_assoc, ιA_one]
  | consS f₁ t₁ =>
    cases w₂ with
    | base b₂ =>
      simp only [lambdaSMon_base, lambdaSMon_consS, map_add, LinearMap.add_apply, bip_ket]
      cases t₁ with
      | base b₁ =>
        simp only [tailAToAlt, actTailA, ipAltMon, ipTailA, mulBS, map_one, mul_one,
          zero_add]
        have h : f₁.val * (melBaseEmbed b₂ * (centerS f).val) =
            melBaseEmbed b₂ * (f₁.val * (centerS f).val) := by ring
        rw [h, melExpect_mul_iota, ES_centerS_right, mul_comm f₁.val f]
        ring
      | consA a₁ t₁' =>
        simp [tailAToAlt, actTailA, ipAltMon, ipTailA]
    | consA a₂ t₂ =>
      simp only [lambdaSMon_consS, lambdaSMon_consA, map_add, LinearMap.add_apply, bip_ket]
      cases t₁ with
      | base b₁ =>
        simp [tailAToAlt, actTailA, ipAltMon, ipTailA]
      | consA a₁ t₁' =>
        simp only [tailAToAlt, actTailA, ipAltMon, ipTailA, mulLeftBA, map_one, mul_one,
          ES_centerS_right, symAdj_mul, symAdj_baseEmbed, ιA_one, mul_one, zero_add,
          mul_assoc, mul_comm f₁.val f]
    | consS f₂ t₂ =>
      simp only [lambdaSMon_consS, map_add, LinearMap.add_apply, bip_ket]
      have h1 : ipAltMon 1 (tailAToAlt (actTailA (melExpect (f * f₁.val)) t₁))
          (.consS f₂ t₂) = 0 := by cases t₁ <;> rfl
      have h2 : ipAltMon 1 (.consS f₁ t₁)
          (tailAToAlt (actTailA (melExpect (f * f₂.val)) t₂)) = 0 := by cases t₂ <;> rfl
      rw [h1, h2, add_zero, add_zero]
      simp only [ipAltMon, map_one, mul_one, ES_centerS_left, ES_centerS_right]
      congr 1
      congr 1
      ring

lemma bip_lambdaS_adjoint (f : MelAlg) (x y : AltVec) :
    bip 1 (lambdaS f x) y = bip 1 x (lambdaS f y) := by
  have h1 : ∀ w₁ : AltMon, bip 1 (lambdaS f (ket w₁)) = (bip 1 (ket w₁)).comp (lambdaS f) :=
    fun w₁ => lhom_ext_ket fun w₂ => bip_lambdaS_adjoint_ket f w₁ w₂
  exact DFunLike.congr_fun (DFunLike.congr_fun (lhom_ext_ket (φ := (bip 1).comp (lambdaS f))
    (ψ := (bip 1).compl₂ (lambdaS f)) h1) x) y

lemma equivV_lambdaA (a : A) {u v : AltVec} (h : EquivV u v) :
    EquivV (lambdaA a u) (lambdaA a v) := fun w => by
  rw [bip_lambdaA_adjoint, bip_lambdaA_adjoint]
  have hb : bip 1 u = bip 1 v := lhom_ext_ket h
  rw [hb]

lemma equivV_lambdaS (f : MelAlg) {u v : AltVec} (h : EquivV u v) :
    EquivV (lambdaS f u) (lambdaS f v) := fun w => by
  rw [bip_lambdaS_adjoint, bip_lambdaS_adjoint]
  have hb : bip 1 u = bip 1 v := lhom_ext_ket h
  rw [hb]

lemma lambdaA_tailS_equiv (a : A) (b : B) (t : TailS) :
    EquivV (lambdaA a (ket (tailSToAlt (actTailS b t))))
      (ket (tailSToAlt (actTailS (quartetSymModel.E a * b) t)) +
        ket (.consA (mulRightBA (centerA a) b) t)) := by
  cases t with
  | base b₀ =>
    rw [actTailS, tailSToAlt, lambdaA_ket, lambdaAMon_base]
    refine equivV_add ?_ ?_
    · rw [actTailS, tailSToAlt, mul_assoc]; exact equivV_refl _
    · refine equivV_trans (equivV_consA_balance (centerA a) (b * b₀) (.base 1)) ?_
      refine equivV_trans ?_ (equivV_symm (equivV_consA_balance (centerA a) b (.base b₀)))
      rw [actTailS, actTailS, mul_one]
      exact equivV_refl _
  | consS f t' =>
    rw [actTailS, tailSToAlt, lambdaA_ket, lambdaAMon_consS]
    refine equivV_add ?_ ?_
    · have h : mulBS (quartetSymModel.E a) (mulBS b f) =
          mulBS (quartetSymModel.E a * b) f := by
        apply Subtype.ext; simp [mulBS, map_mul, mul_assoc]
      rw [h]; exact equivV_refl _
    · exact equivV_symm (equivV_consA_balance (centerA a) b (.consS f t'))

lemma lambdaS_tailA_equiv (f : MelAlg) (b : B) (t : TailA) :
    EquivV (lambdaS f (ket (tailAToAlt (actTailA b t))))
      (ket (tailAToAlt (actTailA (melExpect f * b) t)) +
        ket (.consS (mulBS b (centerS f)) t)) := by
  cases t with
  | base b₀ =>
    rw [actTailA, tailAToAlt, lambdaS_ket, lambdaSMon_base]
    refine equivV_add ?_ ?_
    · rw [actTailA, tailAToAlt, mul_assoc]; exact equivV_refl _
    · refine equivV_trans (equivV_consS_balance (centerS f) (b * b₀) (.base 1)) ?_
      refine equivV_trans ?_ (equivV_symm (equivV_consS_balance (centerS f) b (.base b₀)))
      rw [actTailA, actTailA, mul_one]
      exact equivV_refl _
  | consA a t' =>
    rw [actTailA, tailAToAlt, lambdaS_ket, lambdaSMon_consA]
    refine equivV_add ?_ ?_
    · have h : mulLeftBA (melExpect f) (mulLeftBA b a) =
          mulLeftBA (melExpect f * b) a := by
        apply Subtype.ext; simp [mulLeftBA, ιA_mul, mul_assoc]
      rw [h]; exact equivV_refl _
    · exact equivV_symm (equivV_consS_balance (centerS f) b (.consA a t'))

lemma equivV_tailSToAlt_add (b₁ b₂ : B) (t : TailS) :
    EquivV (ket (tailSToAlt (actTailS (b₁ + b₂) t)))
      (ket (tailSToAlt (actTailS b₁ t)) + ket (tailSToAlt (actTailS b₂ t))) := by
  cases t with
  | base b₀ =>
    simp only [actTailS, tailSToAlt, add_mul]
    exact equivV_base_add _ _
  | consS f t' =>
    simp only [actTailS, tailSToAlt]
    have h : mulBS (b₁ + b₂) f =
        ⟨(mulBS b₁ f).val + (mulBS b₂ f).val, by
          rw [map_add, (mulBS b₁ f).property, (mulBS b₂ f).property, add_zero]⟩ := by
      apply Subtype.ext; simp [mulBS, map_add, add_mul]
    rw [h]
    exact equivV_consS_add _ _ _

lemma equivV_tailAToAlt_add (b₁ b₂ : B) (t : TailA) :
    EquivV (ket (tailAToAlt (actTailA (b₁ + b₂) t)))
      (ket (tailAToAlt (actTailA b₁ t)) + ket (tailAToAlt (actTailA b₂ t))) := by
  cases t with
  | base b₀ =>
    simp only [actTailA, tailAToAlt, add_mul]
    exact equivV_base_add _ _
  | consA a t' =>
    simp only [actTailA, tailAToAlt]
    have h : mulLeftBA (b₁ + b₂) a =
        ⟨(mulLeftBA b₁ a).val + (mulLeftBA b₂ a).val, by
          rw [map_add, (mulLeftBA b₁ a).property, (mulLeftBA b₂ a).property, add_zero]⟩ := by
      apply Subtype.ext; simp [mulLeftBA, ιA_add, add_mul]
    rw [h]
    exact equivV_consA_add _ _ _

lemma lambdaA_mul_equiv_ket (a₁ a₂ : A) (w : AltMon) :
    EquivV (lambdaA a₁ (lambdaA a₂ (ket w))) (lambdaA (a₁ * a₂) (ket w)) := by
  rw [lambdaA_ket, lambdaA_ket]
  cases w with
  | base b =>
    simp only [lambdaAMon_base, lambdaAMon_consA, map_add, lambdaA_ket, tailSToAlt, actTailS]
    have hE : quartetSymModel.E (a₁ * a₂) * b =
        quartetSymModel.E a₁ * (quartetSymModel.E a₂ * b) +
          quartetSymModel.E (a₁ * (mulRightBA (centerA a₂) b).val) * 1 := by
      rw [mul_one, mulRightBA_val, centerA_val, sub_mul, mul_sub, EA_sub, ← mul_assoc a₁ a₂,
        EA_mul_right, ← ιA_mul, EA_mul_right]
      ring
    have hC : (mulRightBA (centerA (a₁ * a₂)) b).val =
        (mulRightBA (centerA a₁) (quartetSymModel.E a₂ * b)).val +
          (centerA (a₁ * (mulRightBA (centerA a₂) b).val)).val := by
      have h' : quartetSymModel.E (a₁ * a₂) * b =
          quartetSymModel.E a₁ * (quartetSymModel.E a₂ * b) +
            quartetSymModel.E (a₁ * ((a₂ - ιA (quartetSymModel.E a₂)) * ιA b)) * 1 := hE
      have e1 : quartetSymModel.E (a₁ * ((a₂ - ιA (quartetSymModel.E a₂)) * ιA b)) =
          quartetSymModel.E (a₁ * a₂) * b - quartetSymModel.E a₁ * (quartetSymModel.E a₂ * b) := by
        rw [h']; ring
      simp only [mulRightBA_val, centerA_val]
      rw [e1]
      simp only [ιA_sub, ιA_mul, sub_mul, mul_sub, mul_assoc]
      abel
    have h1 := equivV_base_add (quartetSymModel.E a₁ * (quartetSymModel.E a₂ * b))
      (quartetSymModel.E (a₁ * (mulRightBA (centerA a₂) b).val) * 1)
    have h2 := equivV_consA_add (mulRightBA (centerA a₁) (quartetSymModel.E a₂ * b))
      (centerA (a₁ * (mulRightBA (centerA a₂) b).val)) (.base 1)
    have hC' : mulRightBA (centerA (a₁ * a₂)) b =
        ⟨(mulRightBA (centerA a₁) (quartetSymModel.E a₂ * b)).val +
          (centerA (a₁ * (mulRightBA (centerA a₂) b).val)).val, by
          rw [EA_add, (mulRightBA _ _).property, (centerA _).property, add_zero]⟩ :=
      Subtype.ext hC
    intro u
    have ha := h1 u
    have hb := h2 u
    rw [← hE] at ha
    rw [← hC'] at hb
    simp only [map_add, LinearMap.add_apply] at ha hb ⊢
    rw [ha, hb]
    abel
  | consS f t =>
    simp only [lambdaAMon_consS, lambdaAMon_consA, map_add, lambdaA_ket, tailSToAlt, actTailS]
    have hE : quartetSymModel.E (a₁ * a₂) =
        quartetSymModel.E a₁ * quartetSymModel.E a₂ +
          quartetSymModel.E (a₁ * (centerA a₂).val) := by
      rw [centerA_val, mul_sub, map_sub, EA_mul_right]; ring
    have hC : centerA (a₁ * a₂) =
        ⟨(mulRightBA (centerA a₁) (quartetSymModel.E a₂)).val +
          (centerA (a₁ * (centerA a₂).val)).val, by
          rw [EA_add, (mulRightBA _ _).property, (centerA _).property, add_zero]⟩ := by
      apply Subtype.ext
      simp only [mulRightBA, centerA_val, mul_sub, sub_mul, map_sub, EA_mul_right, ιA_mul]
      abel
    have hS : mulBS (quartetSymModel.E (a₁ * a₂)) f =
        ⟨(mulBS (quartetSymModel.E a₁) (mulBS (quartetSymModel.E a₂) f)).val +
          (mulBS (quartetSymModel.E (a₁ * (centerA a₂).val)) f).val, by
          rw [map_add, (mulBS _ _).property, (mulBS _ _).property, add_zero]⟩ := by
      apply Subtype.ext
      rw [hE]
      simp only [mulBS, map_add, map_mul]
      ring
    have h1 := equivV_consS_add (mulBS (quartetSymModel.E a₁) (mulBS (quartetSymModel.E a₂) f))
      (mulBS (quartetSymModel.E (a₁ * (centerA a₂).val)) f) t
    have h2 := equivV_consA_add (mulRightBA (centerA a₁) (quartetSymModel.E a₂))
      (centerA (a₁ * (centerA a₂).val)) (.consS f t)
    have hbal := equivV_consA_balance (centerA a₁) (quartetSymModel.E a₂) (.consS f t)
    intro u
    have ha := h1 u
    have hb := h2 u
    have hc := hbal u
    rw [← hS] at ha
    rw [← hC] at hb
    simp only [actTailS, map_add, LinearMap.add_apply] at ha hb hc ⊢
    rw [ha, hb, ← hc]
    abel
  | consA a' t =>
    simp only [lambdaAMon_consA, map_add, lambdaA_ket]
    have htail := lambdaA_tailS_equiv a₁ (quartetSymModel.E (a₂ * a'.val)) t
    have hE : quartetSymModel.E (a₁ * a₂ * a'.val) =
        quartetSymModel.E (a₁ * (centerA (a₂ * a'.val)).val) +
          quartetSymModel.E a₁ * quartetSymModel.E (a₂ * a'.val) := by
      rw [centerA_val, mul_sub, map_sub, EA_mul_right, mul_assoc]; ring
    have hC : centerA (a₁ * a₂ * a'.val) =
        ⟨(centerA (a₁ * (centerA (a₂ * a'.val)).val)).val +
          (mulRightBA (centerA a₁) (quartetSymModel.E (a₂ * a'.val))).val, by
          rw [EA_add, (centerA _).property, (mulRightBA _ _).property, add_zero]⟩ := by
      apply Subtype.ext
      simp only [mulRightBA, centerA_val, mul_sub, sub_mul, map_sub, EA_mul_right, ιA_mul,
        mul_assoc]
      abel
    have h1 := equivV_tailSToAlt_add (quartetSymModel.E (a₁ * (centerA (a₂ * a'.val)).val))
      (quartetSymModel.E a₁ * quartetSymModel.E (a₂ * a'.val)) t
    have h2 := equivV_consA_add (centerA (a₁ * (centerA (a₂ * a'.val)).val))
      (mulRightBA (centerA a₁) (quartetSymModel.E (a₂ * a'.val))) t
    intro u
    have ha := h1 u
    have hb := h2 u
    have ht := htail u
    rw [← hE] at ha
    rw [← hC] at hb
    simp only [map_add, LinearMap.add_apply, lambdaA_ket] at ha hb ht ⊢
    rw [ht, ha, hb]
    abel

lemma lambdaS_mul_equiv_ket (f₁ f₂ : MelAlg) (w : AltMon) :
    EquivV (lambdaS f₁ (lambdaS f₂ (ket w))) (lambdaS (f₁ * f₂) (ket w)) := by
  rw [lambdaS_ket, lambdaS_ket]
  cases w with
  | base b =>
    simp only [lambdaSMon_base, lambdaSMon_consS, map_add, lambdaS_ket, tailAToAlt, actTailA]
    have hE : melExpect (f₁ * f₂) * b =
        melExpect f₁ * (melExpect f₂ * b) +
          melExpect (f₁ * (mulBS b (centerS f₂)).val) * 1 := by
      rw [mul_one]
      change _ = _ + melExpect (f₁ * (melBaseEmbed b * (f₂ - melBaseEmbed (melExpect f₂))))
      have h1 : f₁ * (melBaseEmbed b * (f₂ - melBaseEmbed (melExpect f₂))) =
          melBaseEmbed b * (f₁ * f₂) - melBaseEmbed (b * melExpect f₂) * f₁ := by
        rw [map_mul melBaseEmbed]; ring
      rw [h1, map_sub, melExpect_mul_iota, melExpect_mul_iota]
      ring
    have hC : (mulBS b (centerS (f₁ * f₂))).val =
        (mulBS (melExpect f₂ * b) (centerS f₁)).val +
          (centerS (f₁ * (mulBS b (centerS f₂)).val)).val := by
      have hX : melExpect (f₁ * (mulBS b (centerS f₂)).val) =
          melExpect (f₁ * f₂) * b - melExpect f₁ * (melExpect f₂ * b) := by
        rw [hE]; ring
      change melBaseEmbed b * (f₁ * f₂ - melBaseEmbed (melExpect (f₁ * f₂))) =
        melBaseEmbed (melExpect f₂ * b) * (f₁ - melBaseEmbed (melExpect f₁)) +
          (f₁ * (mulBS b (centerS f₂)).val -
            melBaseEmbed (melExpect (f₁ * (mulBS b (centerS f₂)).val)))
      rw [hX]
      change _ = _ + (f₁ * (melBaseEmbed b * (f₂ - melBaseEmbed (melExpect f₂))) - _)
      simp only [map_sub melBaseEmbed, map_mul melBaseEmbed]
      ring
    have hC' : mulBS b (centerS (f₁ * f₂)) =
        ⟨(mulBS (melExpect f₂ * b) (centerS f₁)).val +
          (centerS (f₁ * (mulBS b (centerS f₂)).val)).val, by
          rw [map_add, (mulBS _ _).property, (centerS _).property, add_zero]⟩ :=
      Subtype.ext hC
    have h1 := equivV_base_add (melExpect f₁ * (melExpect f₂ * b))
      (melExpect (f₁ * (mulBS b (centerS f₂)).val) * 1)
    have h2 := equivV_consS_add (mulBS (melExpect f₂ * b) (centerS f₁))
      (centerS (f₁ * (mulBS b (centerS f₂)).val)) (.base 1)
    intro u
    have ha := h1 u
    have hb := h2 u
    rw [← hE] at ha
    rw [← hC'] at hb
    simp only [map_add, LinearMap.add_apply] at ha hb ⊢
    rw [ha, hb]
    abel
  | consA a t =>
    simp only [lambdaSMon_consS, lambdaSMon_consA, map_add, lambdaS_ket, tailAToAlt, actTailA]
    have hE : melExpect (f₁ * f₂) =
        melExpect f₁ * melExpect f₂ + melExpect (f₁ * (centerS f₂).val) := by
      rw [centerS_val, mul_sub, map_sub, melExpect_iota_mul]; ring
    have hC : centerS (f₁ * f₂) =
        ⟨(mulBS (melExpect f₂) (centerS f₁)).val + (centerS (f₁ * (centerS f₂).val)).val, by
          rw [map_add, (mulBS _ _).property, (centerS _).property, add_zero]⟩ := by
      apply Subtype.ext
      simp only [mulBS, centerS_val, mul_sub, map_sub, melExpect_iota_mul, map_mul]
      ring
    have hA : mulLeftBA (melExpect (f₁ * f₂)) a =
        ⟨(mulLeftBA (melExpect f₁) (mulLeftBA (melExpect f₂) a)).val +
          (mulLeftBA (melExpect (f₁ * (centerS f₂).val)) a).val, by
          rw [EA_add, (mulLeftBA _ _).property, (mulLeftBA _ _).property, add_zero]⟩ := by
      apply Subtype.ext
      rw [hE]
      simp only [mulLeftBA, ιA_add, ιA_mul, add_mul, mul_assoc]
    have h1 := equivV_consA_add (mulLeftBA (melExpect f₁) (mulLeftBA (melExpect f₂) a))
      (mulLeftBA (melExpect (f₁ * (centerS f₂).val)) a) t
    have h2 := equivV_consS_add (mulBS (melExpect f₂) (centerS f₁))
      (centerS (f₁ * (centerS f₂).val)) (.consA a t)
    have hbal := equivV_consS_balance (centerS f₁) (melExpect f₂) (.consA a t)
    intro u
    have ha := h1 u
    have hb := h2 u
    have hc := hbal u
    rw [← hA] at ha
    rw [← hC] at hb
    simp only [actTailA, map_add, LinearMap.add_apply] at ha hb hc ⊢
    rw [ha, hb, ← hc]
    abel
  | consS f' t =>
    simp only [lambdaSMon_consS, map_add, lambdaS_ket]
    have htail := lambdaS_tailA_equiv f₁ (melExpect (f₂ * f'.val)) t
    have hE : melExpect (f₁ * f₂ * f'.val) =
        melExpect (f₁ * (centerS (f₂ * f'.val)).val) + melExpect f₁ * melExpect (f₂ * f'.val) := by
      rw [centerS_val, mul_sub, map_sub, melExpect_iota_mul, mul_assoc]; ring
    have hC : centerS (f₁ * f₂ * f'.val) =
        ⟨(centerS (f₁ * (centerS (f₂ * f'.val)).val)).val +
          (mulBS (melExpect (f₂ * f'.val)) (centerS f₁)).val, by
          rw [map_add, (centerS _).property, (mulBS _ _).property, add_zero]⟩ := by
      apply Subtype.ext
      simp only [mulBS, centerS_val, mul_sub, map_sub, melExpect_iota_mul, map_mul, mul_assoc]
      ring
    have h1 := equivV_tailAToAlt_add (melExpect (f₁ * (centerS (f₂ * f'.val)).val))
      (melExpect f₁ * melExpect (f₂ * f'.val)) t
    have h2 := equivV_consS_add (centerS (f₁ * (centerS (f₂ * f'.val)).val))
      (mulBS (melExpect (f₂ * f'.val)) (centerS f₁)) t
    intro u
    have ha := h1 u
    have hb := h2 u
    have ht := htail u
    rw [← hE] at ha
    rw [← hC] at hb
    simp only [map_add, LinearMap.add_apply, lambdaS_ket] at ha hb ht ⊢
    rw [ht, ha, hb]
    abel

lemma lambdaA_iota_equiv_lambdaS_iota (b : B) (w : AltMon) :
    EquivV (lambdaA (ιA b) (ket w)) (lambdaS (melBaseEmbed b) (ket w)) := by
  rw [lambdaA_ket, lambdaS_ket]
  cases w with
  | base b₀ =>
    simp only [lambdaAMon_base, lambdaSMon_base, EA_iota, melExpect_iota]
    have hA : mulRightBA (centerA (ιA b)) b₀ = ⟨0, ContinuousLinearMap.map_zero _⟩ := by
      apply Subtype.ext; simp [mulRightBA, centerA_iota]
    have hS : mulBS b₀ (centerS (melBaseEmbed b)) = ⟨0, ContinuousLinearMap.map_zero _⟩ := by
      apply Subtype.ext; simp [mulBS, centerS_iota]
    rw [hA, hS]
    intro u
    have ha := equivV_consA_zero (.base 1) u
    have hs := equivV_consS_zero (.base 1) u
    simp only [map_add, LinearMap.add_apply, map_zero, LinearMap.zero_apply] at ha hs ⊢
    rw [ha, hs]
  | consA a t =>
    simp only [lambdaAMon_consA, lambdaSMon_consA, melExpect_iota]
    have hA : centerA (ιA b * a.val) = mulLeftBA b a := by
      apply Subtype.ext
      simp [centerA_val, mulLeftBA, EA_mul_left, a.property, ιA_zero]
    have hE : quartetSymModel.E (ιA b * a.val) = 0 := by
      rw [EA_mul_left, a.property, mul_zero]
    have hS : centerS (melBaseEmbed b) = ⟨0,
    ContinuousLinearMap.map_zero _⟩ := Subtype.ext (centerS_iota b)
    have htail : EquivV (ket (tailSToAlt (actTailS 0 t))) 0 := by
      cases t with
      | base b₀ =>
        simp only [actTailS, tailSToAlt, zero_mul]
        exact equivV_base_zero
      | consS f t' =>
        simp only [actTailS, tailSToAlt]
        have h0 : mulBS 0 f = ⟨0,
        ContinuousLinearMap.map_zero _⟩ := by apply Subtype.ext; simp [mulBS]
        rw [h0]
        exact equivV_consS_zero t'
    rw [hA, hE, hS]
    intro u
    have ht := htail u
    have hs := equivV_consS_zero (.consA a t) u
    simp only [map_add, LinearMap.add_apply, map_zero, LinearMap.zero_apply] at ht hs ⊢
    rw [ht, hs]
  | consS f t =>
    simp only [lambdaAMon_consS, lambdaSMon_consS, EA_iota]
    have hS : centerS (melBaseEmbed b * f.val) = mulBS b f := by
      apply Subtype.ext
      simp [centerS_val, mulBS, melExpect_mul_iota, f.property]
    have hE : melExpect (melBaseEmbed b * f.val) = 0 := by
      rw [melExpect_mul_iota, f.property, mul_zero]
    have hA : centerA (ιA b) = ⟨0, ContinuousLinearMap.map_zero _⟩ := Subtype.ext (centerA_iota b)
    have htail : EquivV (ket (tailAToAlt (actTailA 0 t))) 0 := by
      cases t with
      | base b₀ =>
        simp only [actTailA, tailAToAlt, zero_mul]
        exact equivV_base_zero
      | consA a t' =>
        simp only [actTailA, tailAToAlt]
        have h0 : mulLeftBA 0 a = ⟨0, ContinuousLinearMap.map_zero _⟩ := by
          apply Subtype.ext; simp [mulLeftBA, ιA_zero]
        rw [h0]
        exact equivV_consA_zero t'
    rw [hS, hE, hA]
    intro u
    have ht := htail u
    have ha := equivV_consA_zero (.consS f t) u
    simp only [map_add, LinearMap.add_apply, map_zero, LinearMap.zero_apply] at ht ha ⊢
    rw [ht, ha]

lemma lambdaA_one_equiv_ket (w : AltMon) :
    EquivV (lambdaA 1 (ket w)) (ket w) := by
  rw [lambdaA_ket]
  cases w with
  | base b =>
    simp only [lambdaAMon_base, EA_one, one_mul]
    have h0 : mulRightBA (centerA 1) b = ⟨0, ContinuousLinearMap.map_zero _⟩ := by
      apply Subtype.ext; simp [mulRightBA, centerA_val, EA_one, ιA_one]
    rw [h0]
    intro u
    have ha := equivV_consA_zero (.base 1) u
    simp only [map_add, LinearMap.add_apply, map_zero, LinearMap.zero_apply] at ha ⊢
    rw [ha, add_zero]
  | consA a t =>
    simp only [lambdaAMon_consA, one_mul, centerA_eq_self, a.property]
    have htail : EquivV (ket (tailSToAlt (actTailS 0 t))) 0 := by
      cases t with
      | base b₀ => simp only [actTailS, tailSToAlt, zero_mul]; exact equivV_base_zero
      | consS f t' =>
        simp only [actTailS, tailSToAlt]
        have h0 : mulBS 0 f = ⟨0,
        ContinuousLinearMap.map_zero _⟩ := by apply Subtype.ext; simp [mulBS]
        rw [h0]; exact equivV_consS_zero t'
    intro u
    have ht := htail u
    simp only [map_add, LinearMap.add_apply, map_zero, LinearMap.zero_apply] at ht ⊢
    rw [ht, add_zero]
  | consS f t =>
    simp only [lambdaAMon_consS, EA_one]
    have hf : mulBS 1 f = f := by apply Subtype.ext; simp [mulBS]
    have h0 : centerA 1 = ⟨0, ContinuousLinearMap.map_zero _⟩ := by
      apply Subtype.ext; simp [centerA_val, EA_one, ιA_one]
    rw [hf, h0]
    intro u
    have ha := equivV_consA_zero (.consS f t) u
    simp only [map_add, LinearMap.add_apply, map_zero, LinearMap.zero_apply] at ha ⊢
    rw [ha, add_zero]

lemma lambdaS_one_equiv_ket (w : AltMon) :
    EquivV (lambdaS 1 (ket w)) (ket w) := by
  have h := equivV_symm (lambdaA_iota_equiv_lambdaS_iota 1 w)
  rw [ιA_one, map_one] at h
  exact equivV_trans h (lambdaA_one_equiv_ket w)

lemma lambdaA_add_equiv_ket (a₁ a₂ : A) (w : AltMon) :
    EquivV (lambdaA (a₁ + a₂) (ket w)) (lambdaA a₁ (ket w) + lambdaA a₂ (ket w)) := by
  rw [lambdaA_ket, lambdaA_ket, lambdaA_ket]
  cases w with
  | base b =>
    simp only [lambdaAMon_base, map_add, add_mul]
    have hC : mulRightBA (centerA (a₁ + a₂)) b =
        ⟨(mulRightBA (centerA a₁) b).val + (mulRightBA (centerA a₂) b).val, by
          rw [EA_add, (mulRightBA _ _).property, (mulRightBA _ _).property, add_zero]⟩ := by
      apply Subtype.ext
      simp only [mulRightBA, centerA_val, map_add, sub_mul, add_mul]
      abel
    rw [hC]
    intro u
    have h1 := equivV_base_add (quartetSymModel.E a₁ * b) (quartetSymModel.E a₂ * b) u
    have h2 := equivV_consA_add (mulRightBA (centerA a₁) b) (mulRightBA (centerA a₂) b) (.base 1) u
    simp only [map_add, LinearMap.add_apply] at h1 h2 ⊢
    rw [h1, h2]
    abel
  | consA a' t =>
    simp only [lambdaAMon_consA, add_mul, map_add]
    have hC : centerA (a₁ * a'.val + a₂ * a'.val) =
        ⟨(centerA (a₁ * a'.val)).val + (centerA (a₂ * a'.val)).val, by
          rw [EA_add, (centerA _).property, (centerA _).property, add_zero]⟩ := by
      apply Subtype.ext
      simp only [centerA_val, map_add]
      abel
    rw [hC]
    intro u
    have h1 := equivV_consA_add (centerA (a₁ * a'.val)) (centerA (a₂ * a'.val)) t u
    have h2 := equivV_tailSToAlt_add (quartetSymModel.E (a₁ * a'.val))
      (quartetSymModel.E (a₂ * a'.val)) t u
    simp only [map_add, LinearMap.add_apply] at h1 h2 ⊢
    rw [h1, h2]
    abel
  | consS f t =>
    simp only [lambdaAMon_consS, map_add]
    have hS : mulBS (quartetSymModel.E a₁ + quartetSymModel.E a₂) f =
        ⟨(mulBS (quartetSymModel.E a₁) f).val + (mulBS (quartetSymModel.E a₂) f).val, by
          rw [map_add, (mulBS _ _).property, (mulBS _ _).property, add_zero]⟩ := by
      apply Subtype.ext; simp [mulBS, map_add, add_mul]
    have hC : centerA (a₁ + a₂) =
        ⟨(centerA a₁).val + (centerA a₂).val, by
          rw [EA_add, (centerA _).property, (centerA _).property, add_zero]⟩ := by
      apply Subtype.ext; simp only [centerA_val, map_add]; abel
    rw [hS, hC]
    intro u
    have h1 := equivV_consS_add (mulBS (quartetSymModel.E a₁) f)
      (mulBS (quartetSymModel.E a₂) f) t u
    have h2 := equivV_consA_add (centerA a₁) (centerA a₂) (.consS f t) u
    simp only [map_add, LinearMap.add_apply] at h1 h2 ⊢
    rw [h1, h2]
    abel

lemma lambdaS_add_equiv_ket (f₁ f₂ : MelAlg) (w : AltMon) :
    EquivV (lambdaS (f₁ + f₂) (ket w)) (lambdaS f₁ (ket w) + lambdaS f₂ (ket w)) := by
  rw [lambdaS_ket, lambdaS_ket, lambdaS_ket]
  cases w with
  | base b =>
    simp only [lambdaSMon_base, map_add, add_mul]
    have hC : mulBS b (centerS (f₁ + f₂)) =
        ⟨(mulBS b (centerS f₁)).val + (mulBS b (centerS f₂)).val, by
          rw [map_add, (mulBS _ _).property, (mulBS _ _).property, add_zero]⟩ := by
      apply Subtype.ext; simp only [mulBS, centerS_val, map_add]; ring
    rw [hC]
    intro u
    have h1 := equivV_base_add (melExpect f₁ * b) (melExpect f₂ * b) u
    have h2 := equivV_consS_add (mulBS b (centerS f₁)) (mulBS b (centerS f₂)) (.base 1) u
    simp only [map_add, LinearMap.add_apply] at h1 h2 ⊢
    rw [h1, h2]
    abel
  | consA a t =>
    simp only [lambdaSMon_consA, map_add]
    have hA : mulLeftBA (melExpect f₁ + melExpect f₂) a =
        ⟨(mulLeftBA (melExpect f₁) a).val + (mulLeftBA (melExpect f₂) a).val, by
          rw [EA_add, (mulLeftBA _ _).property, (mulLeftBA _ _).property, add_zero]⟩ := by
      apply Subtype.ext; simp [mulLeftBA, ιA_add, add_mul]
    have hC : centerS (f₁ + f₂) =
        ⟨(centerS f₁).val + (centerS f₂).val, by
          rw [map_add, (centerS _).property, (centerS _).property, add_zero]⟩ := by
      apply Subtype.ext; simp only [centerS_val, map_add]; abel
    rw [hA, hC]
    intro u
    have h1 := equivV_consA_add (mulLeftBA (melExpect f₁) a) (mulLeftBA (melExpect f₂) a) t u
    have h2 := equivV_consS_add (centerS f₁) (centerS f₂) (.consA a t) u
    simp only [map_add, LinearMap.add_apply] at h1 h2 ⊢
    rw [h1, h2]
    abel
  | consS f' t =>
    simp only [lambdaSMon_consS, add_mul, map_add]
    have hC : centerS (f₁ * f'.val + f₂ * f'.val) =
        ⟨(centerS (f₁ * f'.val)).val + (centerS (f₂ * f'.val)).val, by
          rw [map_add, (centerS _).property, (centerS _).property, add_zero]⟩ := by
      apply Subtype.ext; simp only [centerS_val, map_add]; abel
    rw [hC]
    intro u
    have h1 := equivV_consS_add (centerS (f₁ * f'.val)) (centerS (f₂ * f'.val)) t u
    have h2 := equivV_tailAToAlt_add (melExpect (f₁ * f'.val)) (melExpect (f₂ * f'.val)) t u
    simp only [map_add, LinearMap.add_apply] at h1 h2 ⊢
    rw [h1, h2]
    abel

lemma equivV_tailSToAlt_smul (r : ℝ) (b : B) (t : TailS) :
    EquivV (ket (tailSToAlt (actTailS (r • b) t))) (r • ket (tailSToAlt (actTailS b t))) := by
  cases t with
  | base b₀ =>
    simp only [actTailS, tailSToAlt, smul_mul_assoc]
    exact equivV_base_smul r _
  | consS f t' =>
    simp only [actTailS, tailSToAlt]
    have h : mulBS (r • b) f =
        ⟨r • (mulBS b f).val, by rw [map_smul, (mulBS b f).property, smul_zero]⟩ := by
      apply Subtype.ext; simp [mulBS, map_smul]
    rw [h]
    exact equivV_consS_smul r _ _

lemma equivV_tailAToAlt_smul (r : ℝ) (b : B) (t : TailA) :
    EquivV (ket (tailAToAlt (actTailA (r • b) t))) (r • ket (tailAToAlt (actTailA b t))) := by
  cases t with
  | base b₀ =>
    simp only [actTailA, tailAToAlt, smul_mul_assoc]
    exact equivV_base_smul r _
  | consA a t' =>
    simp only [actTailA, tailAToAlt]
    have h : mulLeftBA (r • b) a =
        ⟨r • (mulLeftBA b a).val, by rw [map_smul, (mulLeftBA b a).property, smul_zero]⟩ := by
      apply Subtype.ext; simp [mulLeftBA]
    rw [h]
    exact equivV_consA_smul r _ _

lemma lambdaA_smul_equiv_ket (r : ℝ) (a : A) (w : AltMon) :
    EquivV (lambdaA (r • a) (ket w)) (r • lambdaA a (ket w)) := by
  rw [lambdaA_ket, lambdaA_ket]
  cases w with
  | base b =>
    simp only [lambdaAMon_base, map_smul, smul_mul_assoc, smul_add]
    have hC : mulRightBA (centerA (r • a)) b =
        ⟨r • (mulRightBA (centerA a) b).val, by
          rw [map_smul, (mulRightBA _ _).property, smul_zero]⟩ := by
      apply Subtype.ext
      simp only [mulRightBA, centerA_val, map_smul, smul_sub, smul_mul_assoc, sub_mul]
    rw [hC]
    exact equivV_add (equivV_base_smul r _) (equivV_consA_smul r _ _)
  | consA a' t =>
    simp only [lambdaAMon_consA, smul_mul_assoc, map_smul, smul_add]
    have hC : centerA (r • (a * a'.val)) =
        ⟨r • (centerA (a * a'.val)).val, by rw [map_smul, (centerA _).property, smul_zero]⟩ := by
      apply Subtype.ext; simp only [centerA_val, map_smul, smul_sub]
    rw [hC]
    exact equivV_add (equivV_consA_smul r _ _) (equivV_tailSToAlt_smul r _ _)
  | consS f t =>
    simp only [lambdaAMon_consS, map_smul, smul_add]
    have hS : mulBS (r • quartetSymModel.E a) f =
        ⟨r • (mulBS (quartetSymModel.E a) f).val, by
          rw [map_smul, (mulBS _ _).property, smul_zero]⟩ := by
      apply Subtype.ext; simp [mulBS, map_smul]
    have hC : centerA (r • a) =
        ⟨r • (centerA a).val, by rw [map_smul, (centerA _).property, smul_zero]⟩ := by
      apply Subtype.ext; simp only [centerA_val, map_smul, smul_sub]
    rw [hS, hC]
    exact equivV_add (equivV_consS_smul r _ _) (equivV_consA_smul r _ _)

lemma lambdaS_smul_equiv_ket (r : ℝ) (f : MelAlg) (w : AltMon) :
    EquivV (lambdaS (r • f) (ket w)) (r • lambdaS f (ket w)) := by
  rw [lambdaS_ket, lambdaS_ket]
  cases w with
  | base b =>
    simp only [lambdaSMon_base, map_smul, smul_mul_assoc, smul_add]
    have hC : mulBS b (centerS (r • f)) =
        ⟨r • (mulBS b (centerS f)).val, by rw [map_smul, (mulBS _ _).property, smul_zero]⟩ := by
      apply Subtype.ext
      simp only [mulBS, centerS_val, map_smul, smul_sub, mul_smul_comm, mul_sub]
    rw [hC]
    exact equivV_add (equivV_base_smul r _) (equivV_consS_smul r _ _)
  | consA a t =>
    simp only [lambdaSMon_consA, map_smul, smul_add]
    have hA : mulLeftBA (r • melExpect f) a =
        ⟨r • (mulLeftBA (melExpect f) a).val, by
          rw [map_smul, (mulLeftBA _ _).property, smul_zero]⟩ := by
      apply Subtype.ext; simp [mulLeftBA]
    have hC : centerS (r • f) =
        ⟨r • (centerS f).val, by rw [map_smul, (centerS _).property, smul_zero]⟩ := by
      apply Subtype.ext; simp only [centerS_val, map_smul, smul_sub]
    rw [hA, hC]
    exact equivV_add (equivV_consA_smul r _ _) (equivV_consS_smul r _ _)
  | consS f' t =>
    simp only [lambdaSMon_consS, smul_mul_assoc, map_smul, smul_add]
    have hC : centerS (r • (f * f'.val)) =
        ⟨r • (centerS (f * f'.val)).val, by rw [map_smul, (centerS _).property, smul_zero]⟩ := by
      apply Subtype.ext; simp only [centerS_val, map_smul, smul_sub]
    rw [hC]
    exact equivV_add (equivV_consS_smul r _ _) (equivV_tailAToAlt_smul r _ _)

lemma equivV_of_ket {φ ψ : AltVec →ₗ[ℝ] AltVec}
    (h : ∀ w : AltMon, EquivV (φ (ket w)) (ψ (ket w))) (x : AltVec) :
    EquivV (φ x) (ψ x) := fun u => by
  have hlin : (bip 1).flip (ket u) ∘ₗ φ = (bip 1).flip (ket u) ∘ₗ ψ :=
    lhom_ext_ket fun w => h w u
  exact DFunLike.congr_fun hlin x

def sec1Head (c : ℝ) : AltMon → A
  | .base b => c • ιA b
  | .consA a (.base b) => c • (a.val * ιA b)
  | _ => 0

def sec2Head (c : ℝ) : AltMon → A
  | .consS _ _ => c • 1
  | .consA a (.consS _ _) => c • a.val
  | _ => 0

def sec2Tail : AltMon → TailS
  | .consS f t => .consS f t
  | .consA _ (.consS f t) => .consS f t
  | _ => .base 0

set_option synthInstance.maxHeartbeats 200000 in -- heavy case split
lemma bip_lambdaA_term_split (T : A) (c₁ c₂ : ℝ) (w₁ w₂ : AltMon) :
    (c₁ * c₂) • bip 1 (ket w₁) (lambdaA T (ket w₂)) =
      quartetSymModel.E (symAdj (sec1Head c₁ w₁) * T * sec1Head c₂ w₂) +
        ipTailS (quartetSymModel.E (symAdj (sec2Head c₁ w₁) * T * sec2Head c₂ w₂))
          (sec2Tail w₁) (sec2Tail w₂) := by
  cases w₁ with
  | base b₁ =>
    cases w₂ with
    | base b₂ =>
      simp only [sec1Head, sec2Head, sec2Tail, symAdj_zero, zero_mul, EA_zero, ipTailS_zero,
        add_zero, lambdaA_ket, lambdaAMon_base, map_add, bip_ket, ipAltMon, symAdj_smul,
        symAdj_baseEmbed, smul_mul_assoc, mul_smul_comm, EA_smul, smul_smul, EA_mul_left,
        EA_mul_right]
      congr 1 <;> ring
    | consA a₂ t₂ =>
      cases t₂ with
      | base b₂ =>
        simp only [sec1Head, sec2Head, sec2Tail, symAdj_zero, zero_mul, EA_zero, ipTailS_zero,
          add_zero, lambdaA_ket, lambdaAMon_consA, map_add, bip_ket, tailSToAlt, actTailS, ipAltMon,
          symAdj_smul, symAdj_baseEmbed, smul_mul_assoc, mul_smul_comm, EA_smul, smul_smul,
          zero_add]
        rw [mul_assoc (ιA b₁), EA_mul_left, ← mul_assoc T a₂.val, EA_mul_right]
        congr 1 <;> ring
      | consS f₂ t₂' =>
        simp only [sec1Head, sec2Head, sec2Tail, symAdj_zero, zero_mul, mul_zero, EA_zero,
          lambdaA_ket, lambdaAMon_consA, tailSToAlt, actTailS,
          map_add, bip_ket, ipAltMon, add_zero, smul_zero, ipTailS_zero]
    | consS f₂ t₂ =>
      simp only [sec1Head, sec2Head, sec2Tail, symAdj_zero, zero_mul, mul_zero, EA_zero,
          lambdaA_ket, lambdaAMon_consS,
          map_add, bip_ket, ipAltMon, add_zero, smul_zero, ipTailS_zero]
  | consA a₁ t₁ =>
    cases t₁ with
    | base b₁ =>
      cases w₂ with
      | base b₂ =>
        simp only [sec1Head, sec2Head, sec2Tail, symAdj_zero, zero_mul, EA_zero, ipTailS_zero,
          add_zero, lambdaA_ket, lambdaAMon_base, map_add, bip_ket, ipAltMon, ipTailS, mulRightBA,
          symAdj_smul, symAdj_mul, symAdj_baseEmbed, smul_mul_assoc, mul_smul_comm, EA_smul,
          smul_smul, zero_add, ιA_one, mul_one]
        rw [← mul_assoc (symAdj a₁.val), EA_mul_right, EA_symAdj_centerA_right,
          mul_assoc (ιA b₁), mul_assoc (ιA b₁), EA_mul_left, EA_mul_right]
        congr 1
        ring
      | consA a₂ t₂ =>
        cases t₂ with
        | base b₂ =>
          simp only [sec1Head, sec2Head, sec2Tail, symAdj_zero, zero_mul, EA_zero, ipTailS_zero,
            add_zero, lambdaA_ket, lambdaAMon_consA, map_add, bip_ket, tailSToAlt, actTailS,
            ipAltMon,
            ipTailS, symAdj_smul, symAdj_mul, symAdj_baseEmbed, smul_mul_assoc, mul_smul_comm,
            EA_smul, smul_smul, ιA_one, mul_one, EA_symAdj_centerA_right]
          rw [mul_assoc (ιA b₁), mul_assoc (ιA b₁), EA_mul_left,
            show symAdj a₁.val * T * (a₂.val * ιA b₂) =
              symAdj a₁.val * (T * a₂.val) * ιA b₂ by simp only [mul_assoc],
            EA_mul_right]
          congr 1 <;> ring
        | consS f₂ t₂' =>
          simp only [sec1Head, sec2Head, sec2Tail, symAdj_zero, zero_mul, mul_zero, EA_zero,
          lambdaA_ket, lambdaAMon_consA, tailSToAlt, actTailS,
          map_add, bip_ket, ipAltMon, ipTailS, add_zero, smul_zero, ipTailS_zero]
      | consS f₂ t₂ =>
        simp only [sec1Head, sec2Head, sec2Tail, symAdj_zero, zero_mul, mul_zero, EA_zero,
          lambdaA_ket, lambdaAMon_consS,
          map_add, bip_ket, ipAltMon, ipTailS, add_zero, smul_zero, ipTailS_zero]
    | consS f₁ t₁' =>
      cases w₂ with
      | base b₂ =>
        simp only [sec1Head, sec2Head, sec2Tail, symAdj_zero, zero_mul, mul_zero, EA_zero,
          lambdaA_ket, lambdaAMon_base,
          map_add, bip_ket, ipAltMon, ipTailS, add_zero, smul_zero, ipTailS_zero]
      | consA a₂ t₂ =>
        cases t₂ with
        | base b₂ =>
          simp only [sec1Head, sec2Head, sec2Tail, symAdj_zero, zero_mul, mul_zero, EA_zero,
          lambdaA_ket, lambdaAMon_consA, tailSToAlt, actTailS,
          map_add, bip_ket, ipAltMon, ipTailS, add_zero, smul_zero, ipTailS_zero]
        | consS f₂ t₂' =>
          have hE : quartetSymModel.E (symAdj (c₁ • a₁.val) * T * (c₂ • a₂.val)) =
              (c₁ * c₂) •
                quartetSymModel.E (symAdj a₁.val * ιA 1 * (centerA (T * a₂.val)).val) := by
            rw [ιA_one, mul_one, EA_symAdj_centerA_right, symAdj_smul, smul_mul_assoc,
              smul_mul_assoc, mul_smul_comm, EA_smul, EA_smul, smul_smul, mul_assoc]
          simp only [sec1Head, sec2Head, sec2Tail, symAdj_zero, zero_mul, EA_zero, zero_add,
            lambdaA_ket, lambdaAMon_consA, tailSToAlt, actTailS, map_add, bip_ket, ipAltMon,
            add_zero]
          rw [hE, ipTailS_smul]
      | consS f₂ t₂ =>
        have hE : quartetSymModel.E (symAdj (c₁ • a₁.val) * T * (c₂ • (1 : A))) =
            (c₁ * c₂) • quartetSymModel.E (symAdj a₁.val * ιA 1 * (centerA T).val) := by
          rw [ιA_one, mul_one, EA_symAdj_centerA_right, symAdj_smul, smul_mul_assoc,
            smul_mul_assoc, mul_smul_comm, mul_one, EA_smul, EA_smul, smul_smul]
        simp only [sec1Head, sec2Head, sec2Tail, symAdj_zero, zero_mul, EA_zero, zero_add,
          lambdaA_ket, lambdaAMon_consS, map_add, bip_ket, ipAltMon]
        rw [hE, ipTailS_smul]
  | consS f₁ t₁ =>
    cases w₂ with
    | base b₂ =>
      simp only [sec1Head, sec2Head, sec2Tail, symAdj_zero, zero_mul, mul_zero, EA_zero,
          lambdaA_ket, lambdaAMon_base,
          map_add, bip_ket, ipAltMon, add_zero, smul_zero, ipTailS_zero]
    | consA a₂ t₂ =>
      cases t₂ with
      | base b₂ =>
        simp only [sec1Head, sec2Head, sec2Tail, symAdj_zero, zero_mul, mul_zero, EA_zero,
          lambdaA_ket, lambdaAMon_consA, tailSToAlt, actTailS,
          map_add, bip_ket, ipAltMon, add_zero, smul_zero, ipTailS_zero]
      | consS f₂ t₂' =>
        have hE : quartetSymModel.E (symAdj (c₁ • (1 : A)) * T * (c₂ • a₂.val)) =
            (c₁ * c₂) • quartetSymModel.E (T * a₂.val) := by
          rw [symAdj_smul, symAdj_one, smul_mul_assoc, one_mul, smul_mul_assoc, mul_smul_comm,
            EA_smul, EA_smul, smul_smul]
        have hM : melExpect (f₁.val *
              melBaseEmbed ((c₁ * c₂) • quartetSymModel.E (T * a₂.val)) * f₂.val) =
            (c₁ * c₂) • melExpect (f₁.val * melBaseEmbed 1 *
              (mulBS (quartetSymModel.E (T * a₂.val)) f₂).val) := by
          rw [mulBS_val, map_one melBaseEmbed, mul_one, map_smul melBaseEmbed, mul_smul_comm,
            smul_mul_assoc, map_smul melExpect, mul_assoc]
        simp only [sec1Head, sec2Head, sec2Tail, symAdj_zero, zero_mul, EA_zero, zero_add,
          lambdaA_ket, lambdaAMon_consA, tailSToAlt, actTailS, map_add, bip_ket, ipAltMon, ipTailS]
        rw [hE, hM, ipTailA_smul]
    | consS f₂ t₂ =>
      have hE : quartetSymModel.E (symAdj (c₁ • (1 : A)) * T * (c₂ • (1 : A))) =
          (c₁ * c₂) • quartetSymModel.E T := by
        rw [symAdj_smul, symAdj_one, smul_mul_assoc, one_mul, smul_mul_assoc, mul_smul_comm,
          mul_one, EA_smul, EA_smul, smul_smul]
      have hM : melExpect (f₁.val * melBaseEmbed ((c₁ * c₂) • quartetSymModel.E T) * f₂.val) =
          (c₁ * c₂) • melExpect (f₁.val * melBaseEmbed 1 *
            (mulBS (quartetSymModel.E T) f₂).val) := by
        rw [mulBS_val, map_one melBaseEmbed, mul_one, map_smul melBaseEmbed, mul_smul_comm,
          smul_mul_assoc, map_smul melExpect, mul_assoc]
      simp only [sec1Head, sec2Head, sec2Tail, symAdj_zero, zero_mul, EA_zero, zero_add,
        lambdaA_ket, lambdaAMon_consS, map_add, bip_ket, ipAltMon, ipTailS, add_zero]
      rw [hE, hM, ipTailA_smul]

lemma bilin_expand (Φ : AltVec →ₗ[ℝ] AltVec →ₗ[ℝ] B) (x : AltVec) :
    Φ x x = x.sum fun w₁ r₁ => x.sum fun w₂ r₂ => (r₁ * r₂) • Φ (ket w₁) (ket w₂) := by
  have hx : x = x.sum fun w r => r • ket w := by
    conv_lhs => rw [← Finsupp.sum_single x]
    simp only [ket, Finsupp.smul_single_one]
  conv_lhs => rw [hx]
  simp only [Finsupp.sum, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [mul_comm]

/-- Positivity of `lambdaA T` on `AltVec` for any positive symmetric `T : A`. -/
lemma pairV_lambdaA_posOp_nonneg {T : A} (hT_sym : symAdj T = T) (hT : PosOp T.val)
    (x : AltVec) : 0 ≤ pairV x (lambdaA T x) := by
  classical
  refine quartetTau_pos (bip 1 x (lambdaA T x)) fun s => ?_
  let K : ℕ := Fintype.card x.support
  let e : Fin K ≃ x.support := (Fintype.equivFin x.support).symm
  let w : Fin K → AltMon := fun p => (e p).val
  let c : Fin K → ℝ := fun p => x (w p)
  have hsum : bip 1 x (lambdaA T x) =
      ∑ p : Fin K, ∑ q : Fin K, (c p * c q) • bip 1 (ket (w p)) (lambdaA T (ket (w q))) := by
    have h1 : bip 1 x (lambdaA T x) =
        x.sum fun w₁ r₁ => x.sum fun w₂ r₂ =>
          (r₁ * r₂) • bip 1 (ket w₁) (lambdaA T (ket w₂)) := by
      exact bilin_expand ((bip 1).compl₂ (lambdaA T)) x
    have hre : ∀ F : AltMon → B, ∑ v ∈ x.support, F v = ∑ p : Fin K, F (w p) := fun F => by
      rw [← Finset.sum_coe_sort x.support F, ← Equiv.sum_comp e]
    rw [h1]
    simp only [Finsupp.sum, hre]
    rfl
  rw [hsum]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul]
  let u1 : Fin K → A := fun p => sec1Head (c p) (w p)
  let a2 : Fin K → A := fun p => sec2Head (c p) (w p)
  let t2 : Fin K → TailS := fun p => sec2Tail (w p)
  let M2 : Fin K → Fin K → B := fun p q => quartetSymModel.E (symAdj (a2 p) * T * a2 q)
  have hM2 : BMatrixPos K M2 := quartetSymE_posOp_cp hT_sym hT a2
  let usum : A := ∑ p : Fin K, u1 p
  have hsec1 : 0 ≤ quartetSymModel.E (symAdj usum * T * usum) s := by
    refine quartetSymModel.positive _ (fun ξ => ?_) s
    change 0 ≤ ⟪ξ, (usum.val.adjoint * T.val * usum.val) ξ⟫
    rw [mul_assoc, mul_apply_eq_comp, mul_apply_eq_comp, ContinuousLinearMap.adjoint_inner_right]
    exact hT (usum.val ξ)
  have hsec1_eq : quartetSymModel.E (symAdj usum * T * usum) s =
      ∑ p, ∑ q, quartetSymModel.E (symAdj (u1 p) * T * u1 q) s := by
    have hadj : symAdj usum = ∑ p : Fin K, symAdj (u1 p) := by
      exact map_sum (AddMonoidHom.mk' symAdj symAdj_add) u1 Finset.univ
    rw [hadj, Finset.sum_mul, Finset.sum_mul, map_sum, FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum, map_sum, FunLike.coe_sum, Finset.sum_apply]
  have hsplit : (∑ p, ∑ q, c p * c q * bip 1 (ket (w p)) (lambdaA T (ket (w q))) s) =
      (∑ p, ∑ q, quartetSymModel.E (symAdj (u1 p) * T * u1 q) s) +
      (∑ p, ∑ q, ipTailS (M2 p q) (t2 p) (t2 q) s) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    have he := congrArg (fun u : B => u s) (bip_lambdaA_term_split T (c p) (c q) (w p) (w q))
    simpa only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, FunLike.coe_add,
      Pi.add_apply] using he
  rw [hsplit, ← hsec1_eq]
  exact add_nonneg hsec1 (ipTailS_pos hM2 t2 s)

set_option synthInstance.maxHeartbeats 100000 in -- instance search on the subalgebra `A`
/-- Boundedness of `lambdaA a` with operator-norm bound `‖a‖`. -/
theorem pairV_lambdaA_le (a : A) (x : AltVec) :
    pairV (lambdaA a x) (lambdaA a x) ≤ ‖a‖ ^ 2 * pairV x x := by
  let T : A := (‖a‖ ^ 2) • (1 : A) - symAdj a * a
  have hT_sym : symAdj T = T := by
    dsimp only [T]
    simp [symAdj_sub, symAdj_smul, symAdj_one, symAdj_mul, symAdj_symAdj]
  have hT_pos : PosOp T.val := fun ξ => by
    change 0 ≤ ⟪ξ, (‖a‖ ^ 2 • (1 : QOp) - a.val.adjoint * a.val) ξ⟫
    rw [_root_.sub_apply, _root_.smul_apply, one_apply_eq_self, mul_apply_eq_comp,
      inner_sub_right, real_inner_smul_right, ContinuousLinearMap.adjoint_inner_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, sub_nonneg]
    have hle := a.val.le_opNorm ξ
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
    rwa [mul_pow] at hsq
  have h0 := pairV_lambdaA_posOp_nonneg hT_sym hT_pos x
  have hsub : EquivV (lambdaA T x) ((‖a‖ ^ 2) • x - lambdaA (symAdj a) (lambdaA a x)) := by
    have h1 := equivV_of_ket (φ := lambdaA ((‖a‖ ^ 2) • (1 : A) + -(symAdj a * a)))
      (ψ := lambdaA ((‖a‖ ^ 2) • (1 : A)) + lambdaA (-(symAdj a * a)))
      (lambdaA_add_equiv_ket ((‖a‖ ^ 2) • (1 : A)) (-(symAdj a * a))) x
    have h2 := equivV_of_ket (φ := lambdaA ((‖a‖ ^ 2) • (1 : A)))
      (ψ := (‖a‖ ^ 2) • lambdaA (1 : A)) (lambdaA_smul_equiv_ket (‖a‖ ^ 2) (1 : A)) x
    have h3 := equivV_of_ket (φ := lambdaA 1) (ψ := LinearMap.id) lambdaA_one_equiv_ket x
    have h4 := equivV_of_ket (φ := lambdaA ((-1 : ℝ) • (symAdj a * a)))
      (ψ := (-1 : ℝ) • lambdaA (symAdj a * a)) (lambdaA_smul_equiv_ket (-1 : ℝ) (symAdj a * a)) x
    have h5 := equivV_of_ket (φ := (lambdaA (symAdj a)).comp (lambdaA a))
      (ψ := lambdaA (symAdj a * a)) (lambdaA_mul_equiv_ket (symAdj a) a) x
    intro w
    have e1 := h1 w
    have e2 := h2 w
    have e3 := h3 w
    have e4 := h4 w
    have e5 := h5 w
    have hT_eq : T = (‖a‖ ^ 2) • (1 : A) + -(symAdj a * a) := sub_eq_add_neg _ _
    have hneg_eq : -(symAdj a * a) = (-1 : ℝ) • (symAdj a * a) := by rw [neg_one_smul]
    rw [hT_eq]
    rw [e1, hneg_eq]
    simp only [map_add, LinearMap.add_apply, map_sub, LinearMap.sub_apply, map_smul,
      LinearMap.smul_apply, LinearMap.id_apply, LinearMap.comp_apply] at e1 e2 e3 e4 e5 ⊢
    rw [e2, e3, e4, ← e5]
    simp only [neg_one_smul, sub_eq_add_neg]
  have hpair : pairV x (lambdaA T x) =
      ‖a‖ ^ 2 * pairV x x - pairV (lambdaA a x) (lambdaA a x) := by
    rw [pairV_symm, equivV_imp_pairV hsub x, pairV_symm]
    simp only [map_sub, map_smul, smul_eq_mul]
    congr 1
    rw [pairV_apply, pairV_apply, bip_lambdaA_adjoint]
  linarith

/-- Boundedness of `lambdaS f` with operator-norm bound `‖f‖`. -/
theorem pairV_lambdaS_le (f : MelAlg) (x : AltVec) :
    pairV (lambdaS f x) (lambdaS f x) ≤ ‖f‖ ^ 2 * pairV x x := by
  let g : MelAlg := ⟨fun p => Real.sqrt (‖f‖ ^ 2 - f p ^ 2), by fun_prop⟩
  have hgsq : g * g = (‖f‖ ^ 2) • (1 : MelAlg) - f * f := by
    ext p
    change Real.sqrt (‖f‖ ^ 2 - f p ^ 2) * Real.sqrt (‖f‖ ^ 2 - f p ^ 2) =
      ‖f‖ ^ 2 * 1 - f p * f p
    have hnn : 0 ≤ ‖f‖ ^ 2 - f p ^ 2 := by
      have h1 : |f p| ≤ ‖f‖ := by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm p
      have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rw [sq_abs] at h2
      linarith
    rw [Real.mul_self_sqrt hnn]
    ring
  have h0 : 0 ≤ pairV (lambdaS g x) (lambdaS g x) := pairV_nonneg _
  have hsub : EquivV (lambdaS (g * g) x)
      ((‖f‖ ^ 2) • x - lambdaS f (lambdaS f x)) := by
    have h1 := equivV_of_ket (φ := lambdaS ((‖f‖ ^ 2) • (1 : MelAlg) + -(f * f)))
      (ψ := lambdaS ((‖f‖ ^ 2) • (1 : MelAlg)) + lambdaS (-(f * f)))
      (lambdaS_add_equiv_ket ((‖f‖ ^ 2) • (1 : MelAlg)) (-(f * f))) x
    have h2 := equivV_of_ket (φ := lambdaS ((‖f‖ ^ 2) • (1 : MelAlg)))
      (ψ := (‖f‖ ^ 2) • lambdaS (1 : MelAlg)) (lambdaS_smul_equiv_ket (‖f‖ ^ 2) (1 : MelAlg)) x
    have h3 := equivV_of_ket (φ := lambdaS 1) (ψ := LinearMap.id) lambdaS_one_equiv_ket x
    have h4 := equivV_of_ket (φ := lambdaS ((-1 : ℝ) • (f * f)))
      (ψ := (-1 : ℝ) • lambdaS (f * f)) (lambdaS_smul_equiv_ket (-1 : ℝ) (f * f)) x
    have h5 := equivV_of_ket (φ := (lambdaS f).comp (lambdaS f))
      (ψ := lambdaS (f * f)) (lambdaS_mul_equiv_ket f f) x
    intro w
    have e1 := h1 w; have e2 := h2 w; have e3 := h3 w; have e4 := h4 w; have e5 := h5 w
    have hgg_eq : g * g = (‖f‖ ^ 2) • (1 : MelAlg) + -(f * f) := by rw [hgsq, sub_eq_add_neg]
    have hneg_eq : -(f * f) = (-1 : ℝ) • (f * f) := by rw [neg_one_smul]
    rw [hgg_eq, e1, hneg_eq]
    simp only [map_add, LinearMap.add_apply, map_sub, LinearMap.sub_apply, map_smul,
      LinearMap.smul_apply, LinearMap.id_apply, LinearMap.comp_apply] at e1 e2 e3 e4 e5 ⊢
    rw [e2, e3, e4, ← e5]
    simp only [neg_one_smul, sub_eq_add_neg]
  have hgg_eq : pairV (lambdaS g x) (lambdaS g x) = pairV x (lambdaS (g * g) x) := by
    have hm := equivV_of_ket (φ := (lambdaS g).comp (lambdaS g)) (ψ := lambdaS (g * g))
      (lambdaS_mul_equiv_ket g g) x
    rw [pairV_apply, bip_lambdaS_adjoint, ← pairV_apply, pairV_symm x]
    exact (equivV_imp_pairV hm x).trans (pairV_symm _ _)
  have hpair : pairV x (lambdaS (g * g) x) =
      ‖f‖ ^ 2 * pairV x x - pairV (lambdaS f x) (lambdaS f x) := by
    rw [pairV_symm, equivV_imp_pairV hsub x, pairV_symm]
    simp only [map_sub, map_smul, smul_eq_mul]
    congr 1
    rw [pairV_apply, pairV_apply, bip_lambdaS_adjoint]
  linarith

/-- Right-multiply a `consS f t` tail by `a : A`; returns the two resulting `(MelCenter, TailA)`
terms. Defined through the mutual recursor so that its defining equations hold by `rfl`. -/
def rhoConsSA (a : A) (f : MelCenter) (t : TailA) :
    (MelCenter × TailA) × (MelCenter × TailA) :=
  @TailA.rec (fun _ => MelCenter → DetCenter → (MelCenter × TailA) × (MelCenter × TailA))
    (fun _ => MelCenter → (MelCenter × TailA) × (MelCenter × TailA))
    (fun b f a' => ((mulBS (quartetSymModel.E (a'.val * ιA b * a)) f, .base 1),
      (f, .consA (centerA (a'.val * ιA b * a)) (.base 1))))
    (fun f' _ ih f a' =>
      ((f, .consA a' (.consS (ih f').1.1 (ih f').1.2)),
        (f, .consA a' (.consS (ih f').2.1 (ih f').2.2))))
    (fun b f => ((mulBS (b * quartetSymModel.E a) f, .base 1),
      (mulBS b f, .consA (centerA a) (.base 1))))
    (fun a' _ ih f => ih f a')
    t f

lemma rhoConsSA_base (a : A) (f : MelCenter) (b : B) :
    rhoConsSA a f (.base b) =
      ((mulBS (b * quartetSymModel.E a) f, .base 1), (mulBS b f, .consA (centerA a) (.base 1))) :=
  rfl

lemma rhoConsSA_consA_base (a : A) (f : MelCenter) (a' : DetCenter) (b : B) :
    rhoConsSA a f (.consA a' (.base b)) =
      ((mulBS (quartetSymModel.E (a'.val * ιA b * a)) f, .base 1),
        (f, .consA (centerA (a'.val * ιA b * a)) (.base 1))) :=
  rfl

lemma rhoConsSA_consA_consS (a : A) (f : MelCenter) (a' : DetCenter) (f' : MelCenter)
    (t' : TailA) :
    rhoConsSA a f (.consA a' (.consS f' t')) =
      ((f, .consA a' (.consS (rhoConsSA a f' t').1.1 (rhoConsSA a f' t').1.2)),
        (f, .consA a' (.consS (rhoConsSA a f' t').2.1 (rhoConsSA a f' t').2.2))) :=
  rfl

/-- Right-multiply a `consA a t` tail by `f : MelAlg`; returns the two resulting
`(DetCenter, TailS)` terms. Defined through the mutual recursor so that its defining equations
hold by `rfl`. -/
def rhoConsAS (f : MelAlg) (a : DetCenter) (t : TailS) :
    (DetCenter × TailS) × (DetCenter × TailS) :=
  @TailS.rec (fun _ => DetCenter → (DetCenter × TailS) × (DetCenter × TailS))
    (fun _ => DetCenter → MelCenter → (DetCenter × TailS) × (DetCenter × TailS))
    (fun b a => ((mulRightBA a (b * melExpect f), .base 1),
      (mulRightBA a b, .consS (centerS f) (.base 1))))
    (fun f' _ ih a => ih a f')
    (fun b a f' => ((mulRightBA a (melExpect (f'.val * melBaseEmbed b * f)), .base 1),
      (a, .consS (centerS (f'.val * melBaseEmbed b * f)) (.base 1))))
    (fun a' _ ih a f' =>
      ((a, .consS f' (.consA (ih a').1.1 (ih a').1.2)),
        (a, .consS f' (.consA (ih a').2.1 (ih a').2.2))))
    t a

lemma rhoConsAS_base (f : MelAlg) (a : DetCenter) (b : B) :
    rhoConsAS f a (.base b) =
      ((mulRightBA a (b * melExpect f), .base 1),
        (mulRightBA a b, .consS (centerS f) (.base 1))) :=
  rfl

lemma rhoConsAS_consS_base (f : MelAlg) (a : DetCenter) (f' : MelCenter) (b : B) :
    rhoConsAS f a (.consS f' (.base b)) =
      ((mulRightBA a (melExpect (f'.val * melBaseEmbed b * f)), .base 1),
        (a, .consS (centerS (f'.val * melBaseEmbed b * f)) (.base 1))) :=
  rfl

lemma rhoConsAS_consS_consA (f : MelAlg) (a : DetCenter) (f' : MelCenter)
    (a' : DetCenter) (t' : TailS) :
    rhoConsAS f a (.consS f' (.consA a' t')) =
      ((a, .consS f' (.consA (rhoConsAS f a' t').1.1 (rhoConsAS f a' t').1.2)),
        (a, .consS f' (.consA (rhoConsAS f a' t').2.1 (rhoConsAS f a' t').2.2))) :=
  rfl

lemma mulBS_assoc (b₁ b₂ : B) (f : MelCenter) :
    mulBS b₁ (mulBS b₂ f) = mulBS (b₁ * b₂) f := by
  apply Subtype.ext; simp [mulBS, map_mul, mul_assoc]

lemma mulBS_comm_left (b₁ b₂ : B) (f : MelCenter) :
    mulBS b₁ (mulBS b₂ f) = mulBS b₂ (mulBS b₁ f) := by
  rw [mulBS_assoc, mulBS_assoc, mul_comm b₁ b₂]

lemma mulLeftBA_mulRightBA (b₁ : B) (a : DetCenter) (b₂ : B) :
    mulLeftBA b₁ (mulRightBA a b₂) = mulRightBA (mulLeftBA b₁ a) b₂ := by
  apply Subtype.ext; simp [mulLeftBA, mulRightBA, mul_assoc]

lemma rhoConsSA_mulBS (a : A) (b : B) (f : MelCenter) (t : TailA) :
    rhoConsSA a (mulBS b f) t =
      ((mulBS b (rhoConsSA a f t).1.1, (rhoConsSA a f t).1.2),
        (mulBS b (rhoConsSA a f t).2.1, (rhoConsSA a f t).2.2)) := by
  cases t with
  | base b₀ =>
    simp only [rhoConsSA_base, mulBS_comm_left]
  | consA a' t' =>
    cases t' with
    | base b₀ => simp only [rhoConsSA_consA_base, mulBS_comm_left]
    | consS f' t'' => rfl

lemma rhoConsAS_mulLeftBA (f : MelAlg) (b : B) (a : DetCenter) (t : TailS) :
    rhoConsAS f (mulLeftBA b a) t =
      ((mulLeftBA b (rhoConsAS f a t).1.1, (rhoConsAS f a t).1.2),
        (mulLeftBA b (rhoConsAS f a t).2.1, (rhoConsAS f a t).2.2)) := by
  cases t with
  | base b₀ =>
    simp only [rhoConsAS_base, mulLeftBA_mulRightBA]
  | consS f' t' =>
    cases t' with
    | base b₀ => simp only [rhoConsAS_consS_base, mulLeftBA_mulRightBA]
    | consA a' t'' => rfl

/-- Right action of `a : A` on alternating monomials. -/
def rhoAMon (a : A) : AltMon → AltVec
  | .base b =>
      ket (.base (b * quartetSymModel.E a)) + ket (.consA (mulLeftBA b (centerA a)) (.base 1))
  | .consA a' (.base b) =>
      ket (.base (quartetSymModel.E (a'.val * ιA b * a))) +
        ket (.consA (centerA (a'.val * ιA b * a)) (.base 1))
  | .consA a' (.consS f t) =>
      let r := rhoConsSA a f t
      ket (.consA a' (.consS r.1.1 r.1.2)) + ket (.consA a' (.consS r.2.1 r.2.2))
  | .consS f t =>
      let r := rhoConsSA a f t
      ket (.consS r.1.1 r.1.2) + ket (.consS r.2.1 r.2.2)

lemma rhoAMon_base (a : A) (b : B) : rhoAMon a (.base b) =
    ket (.base (b * quartetSymModel.E a)) + ket (.consA (mulLeftBA b (centerA a)) (.base 1)) :=
  rfl

lemma rhoAMon_consA_base (a : A) (a' : DetCenter) (b : B) :
    rhoAMon a (.consA a' (.base b)) =
      ket (.base (quartetSymModel.E (a'.val * ιA b * a))) +
        ket (.consA (centerA (a'.val * ιA b * a)) (.base 1)) :=
  rfl

lemma rhoAMon_consA_consS (a : A) (a' : DetCenter) (f : MelCenter) (t : TailA) :
    rhoAMon a (.consA a' (.consS f t)) =
      ket (.consA a' (.consS (rhoConsSA a f t).1.1 (rhoConsSA a f t).1.2)) +
        ket (.consA a' (.consS (rhoConsSA a f t).2.1 (rhoConsSA a f t).2.2)) :=
  rfl

lemma rhoAMon_consS (a : A) (f : MelCenter) (t : TailA) :
    rhoAMon a (.consS f t) =
      ket (.consS (rhoConsSA a f t).1.1 (rhoConsSA a f t).1.2) +
        ket (.consS (rhoConsSA a f t).2.1 (rhoConsSA a f t).2.2) :=
  rfl

/-- Right action of `a : A` as an `ℝ`-linear endomorphism of `AltVec`. -/
def rhoA (a : A) : AltVec →ₗ[ℝ] AltVec :=
  Finsupp.lift AltVec ℝ AltMon (rhoAMon a)

/-- Right action of `f : MelAlg` on alternating monomials. -/
def rhoSMon (f : MelAlg) : AltMon → AltVec
  | .base b =>
      ket (.base (b * melExpect f)) + ket (.consS (mulBS b (centerS f)) (.base 1))
  | .consS f' (.base b) =>
      ket (.base (melExpect (f'.val * melBaseEmbed b * f))) +
        ket (.consS (centerS (f'.val * melBaseEmbed b * f)) (.base 1))
  | .consS f' (.consA a t) =>
      let r := rhoConsAS f a t
      ket (.consS f' (.consA r.1.1 r.1.2)) + ket (.consS f' (.consA r.2.1 r.2.2))
  | .consA a t =>
      let r := rhoConsAS f a t
      ket (.consA r.1.1 r.1.2) + ket (.consA r.2.1 r.2.2)

lemma rhoSMon_base (f : MelAlg) (b : B) : rhoSMon f (.base b) =
    ket (.base (b * melExpect f)) + ket (.consS (mulBS b (centerS f)) (.base 1)) :=
  rfl

lemma rhoSMon_consS_base (f : MelAlg) (f' : MelCenter) (b : B) :
    rhoSMon f (.consS f' (.base b)) =
      ket (.base (melExpect (f'.val * melBaseEmbed b * f))) +
        ket (.consS (centerS (f'.val * melBaseEmbed b * f)) (.base 1)) :=
  rfl

lemma rhoSMon_consS_consA (f : MelAlg) (f' : MelCenter) (a : DetCenter) (t : TailS) :
    rhoSMon f (.consS f' (.consA a t)) =
      ket (.consS f' (.consA (rhoConsAS f a t).1.1 (rhoConsAS f a t).1.2)) +
        ket (.consS f' (.consA (rhoConsAS f a t).2.1 (rhoConsAS f a t).2.2)) :=
  rfl

lemma rhoSMon_consA (f : MelAlg) (a : DetCenter) (t : TailS) :
    rhoSMon f (.consA a t) =
      ket (.consA (rhoConsAS f a t).1.1 (rhoConsAS f a t).1.2) +
        ket (.consA (rhoConsAS f a t).2.1 (rhoConsAS f a t).2.2) :=
  rfl

/-- Right action of `f : MelAlg` as an `ℝ`-linear endomorphism of `AltVec`. -/
def rhoS (f : MelAlg) : AltVec →ₗ[ℝ] AltVec :=
  Finsupp.lift AltVec ℝ AltMon (rhoSMon f)

@[simp] lemma rhoA_ket (a : A) (w : AltMon) : rhoA a (ket w) = rhoAMon a w := by
  simp [rhoA, ket]

@[simp] lemma rhoS_ket (f : MelAlg) (w : AltMon) : rhoS f (ket w) = rhoSMon f w := by
  simp [rhoS, ket]

lemma rhoA_vac_equiv (a : A) :
    EquivV (rhoA a (ket (.base 1))) (lambdaA a (ket (.base 1))) := by
  rw [rhoA_ket, lambdaA_ket, rhoAMon_base, lambdaAMon_base, one_mul, mul_one]
  have hL : mulLeftBA 1 (centerA a) = centerA a := by
    apply Subtype.ext; simp [mulLeftBA, ιA_one]
  have hR : mulRightBA (centerA a) 1 = centerA a := by
    apply Subtype.ext; simp [mulRightBA, ιA_one]
  rw [hL, hR]
  exact equivV_refl _

lemma rhoS_vac_equiv (f : MelAlg) :
    EquivV (rhoS f (ket (.base 1))) (lambdaS f (ket (.base 1))) := by
  rw [rhoS_ket, lambdaS_ket, rhoSMon_base, lambdaSMon_base, one_mul, mul_one]
  exact equivV_refl _

lemma pairV_vac_lambdaA_eq_rhoA (a : A) (x : AltVec) :
    pairV (ket (.base 1)) (lambdaA a x) = pairV (ket (.base 1)) (rhoA a x) := by
  have hlin : (pairV (ket (.base 1))).comp (lambdaA a) =
      (pairV (ket (.base 1))).comp (rhoA a) := by
    refine lhom_ext_ket fun w => ?_
    change pairV (ket (.base 1)) (lambdaA a (ket w)) = pairV (ket (.base 1)) (rhoA a (ket w))
    rw [lambdaA_ket, rhoA_ket]
    cases w with
    | base b =>
      simp only [lambdaAMon_base, rhoAMon_base, pairV_apply, map_add, bip_ket, ipAltMon]
      congr 1; ring_nf
    | consA a' t =>
      cases t with
      | base b =>
        simp only [lambdaAMon_consA, rhoAMon_consA_base, tailSToAlt, actTailS, pairV_apply,
          map_add, bip_ket,
          ipAltMon, one_mul]
        rw [← EA_mul_right (a * a'.val) b, mul_assoc a a'.val (ιA b)]
        rw [ContinuousLinearMap.map_zero, zero_add, add_zero]
        exact quartetSymDom_tau_E_tracial a (a'.val * ιA b)
      | consS f t' =>
        simp [lambdaAMon_consA, rhoAMon_consA_consS, tailSToAlt, actTailS, pairV_apply, ipAltMon]
    | consS f t =>
      simp [lambdaAMon_consS, rhoAMon_consS, pairV_apply, ipAltMon]
  exact DFunLike.congr_fun hlin x

lemma pairV_vac_lambdaS_eq_rhoS (f : MelAlg) (x : AltVec) :
    pairV (ket (.base 1)) (lambdaS f x) = pairV (ket (.base 1)) (rhoS f x) := by
  have hlin : (pairV (ket (.base 1))).comp (lambdaS f) =
      (pairV (ket (.base 1))).comp (rhoS f) := by
    refine lhom_ext_ket fun w => ?_
    change pairV (ket (.base 1)) (lambdaS f (ket w)) = pairV (ket (.base 1)) (rhoS f (ket w))
    rw [lambdaS_ket, rhoS_ket]
    cases w with
    | base b =>
      simp only [lambdaSMon_base, rhoSMon_base, pairV_apply, map_add, bip_ket, ipAltMon]
      congr 1; ring_nf
    | consA a t =>
      simp [lambdaSMon_consA, rhoSMon_consA, pairV_apply, ipAltMon]
    | consS f' t =>
      cases t with
      | base b =>
        simp only [lambdaSMon_consS, rhoSMon_consS_base, tailAToAlt, actTailA, pairV_apply,
          map_add, bip_ket,
          ipAltMon, one_mul]
        rw [← melExpect_iota_mul (f * f'.val) b]
        rw [ContinuousLinearMap.map_zero, zero_add, add_zero]
        congr 2
        ring
      | consA a t' =>
        simp [lambdaSMon_consS, rhoSMon_consS_consA, tailAToAlt, actTailA, pairV_apply, ipAltMon]
  exact DFunLike.congr_fun hlin x

lemma lambdaA_rhoA_comm_ket (a₁ a₂ : A) (w : AltMon) :
    EquivV (lambdaA a₁ (rhoA a₂ (ket w))) (rhoA a₂ (lambdaA a₁ (ket w))) := by
  rw [lambdaA_ket, rhoA_ket]
  cases w with
  | base b =>
    simp only [rhoAMon_base, rhoAMon_consA_base, lambdaAMon_base, lambdaAMon_consA, map_add,
      lambdaA_ket, rhoA_ket, tailSToAlt, actTailS]
    have hE1 : quartetSymModel.E (a₁ * ιA b * a₂) =
        quartetSymModel.E a₁ * (b * quartetSymModel.E a₂) +
          quartetSymModel.E (a₁ * (mulLeftBA b (centerA a₂)).val) * 1 := by
      rw [mul_one, mulLeftBA_val, centerA_val, mul_sub, mul_sub, EA_sub,
        ← mul_assoc a₁ (ιA b) a₂, ← mul_assoc a₁ (ιA b), EA_mul_right, EA_mul_right]
      ring
    have hE2 : quartetSymModel.E (a₁ * ιA b * a₂) =
        quartetSymModel.E a₁ * b * quartetSymModel.E a₂ +
          quartetSymModel.E ((mulRightBA (centerA a₁) b).val * ιA 1 * a₂) := by
      rw [ιA_one, mul_one, mulRightBA_val, centerA_val, sub_mul, sub_mul, EA_sub, EA_mul_left3,
        EA_mul_left]
      ring
    have hC1 : centerA (a₁ * ιA b * a₂) =
        ⟨(mulRightBA (centerA a₁) (b * quartetSymModel.E a₂)).val +
          (centerA (a₁ * (mulLeftBA b (centerA a₂)).val)).val, by
          rw [EA_add, (mulRightBA _ _).property, (centerA _).property, add_zero]⟩ := by
      have e : quartetSymModel.E (a₁ * (ιA b * (a₂ - ιA (quartetSymModel.E a₂)))) =
          quartetSymModel.E (a₁ * ιA b * a₂) -
              quartetSymModel.E a₁ * (b * quartetSymModel.E a₂) := by
        have h' : quartetSymModel.E (a₁ * ιA b * a₂) =
            quartetSymModel.E a₁ * (b * quartetSymModel.E a₂) +
            quartetSymModel.E (a₁ * (ιA b * (a₂ - ιA (quartetSymModel.E a₂)))) * 1 := hE1
        rw [h']; ring
      apply Subtype.ext
      simp only [mulRightBA_val, mulLeftBA_val, centerA_val]
      rw [e]
      simp only [ιA_sub, ιA_mul, sub_mul, mul_sub, mul_assoc]
      abel
    have hC2 : centerA (a₁ * ιA b * a₂) =
        ⟨(mulLeftBA (quartetSymModel.E a₁ * b) (centerA a₂)).val +
          (centerA ((mulRightBA (centerA a₁) b).val * ιA 1 * a₂)).val, by
          rw [EA_add, (mulLeftBA _ _).property, (centerA _).property, add_zero]⟩ := by
      have e : quartetSymModel.E ((a₁ - ιA (quartetSymModel.E a₁)) * ιA b * ιA 1 * a₂) =
          quartetSymModel.E (a₁ * ιA b * a₂) - quartetSymModel.E a₁ * b * quartetSymModel.E a₂ := by
        have h' : quartetSymModel.E (a₁ * ιA b * a₂) =
            quartetSymModel.E a₁ * b * quartetSymModel.E a₂ +
            quartetSymModel.E ((a₁ - ιA (quartetSymModel.E a₁)) * ιA b * ιA 1 * a₂) := hE2
        rw [h']; ring
      apply Subtype.ext
      simp only [mulRightBA_val, mulLeftBA_val, centerA_val]
      rw [e]
      simp only [ιA_sub, ιA_mul, ιA_one, mul_one, sub_mul, mul_sub, mul_assoc]
      abel
    intro u
    have hb1 := equivV_base_add (quartetSymModel.E a₁ * (b * quartetSymModel.E a₂))
      (quartetSymModel.E (a₁ * (mulLeftBA b (centerA a₂)).val) * 1) u
    have hb2 := equivV_base_add (quartetSymModel.E a₁ * b * quartetSymModel.E a₂)
      (quartetSymModel.E ((mulRightBA (centerA a₁) b).val * ιA 1 * a₂)) u
    have hc1 := equivV_consA_add (mulRightBA (centerA a₁) (b * quartetSymModel.E a₂))
      (centerA (a₁ * (mulLeftBA b (centerA a₂)).val)) (.base 1) u
    have hc2 := equivV_consA_add (mulLeftBA (quartetSymModel.E a₁ * b) (centerA a₂))
      (centerA ((mulRightBA (centerA a₁) b).val * ιA 1 * a₂)) (.base 1) u
    rw [← hE1] at hb1; rw [← hE2] at hb2
    rw [← hC1] at hc1; rw [← hC2] at hc2
    simp only [map_add, LinearMap.add_apply] at hb1 hb2 hc1 hc2 ⊢
    let φ : AltVec → B := fun v => bip 1 v (ket u)
    have hL : φ (ket (.base (quartetSymModel.E a₁ * (b * quartetSymModel.E a₂)))) +
        φ (ket (.consA (mulRightBA (centerA a₁) (b * quartetSymModel.E a₂)) (.base 1))) +
        (φ (ket (.consA (centerA (a₁ * (mulLeftBA b (centerA a₂)).val)) (.base 1))) +
          φ (ket (.base (quartetSymModel.E (a₁ * (mulLeftBA b (centerA a₂)).val) * 1)))) =
        φ (ket (.base (quartetSymModel.E (a₁ * ιA b * a₂)))) +
          φ (ket (.consA (centerA (a₁ * ιA b * a₂)) (.base 1))) := by
      dsimp only [φ]; rw [hb1, hc1]; abel
    have hR : φ (ket (.base (quartetSymModel.E a₁ * b * quartetSymModel.E a₂))) +
        φ (ket (.consA (mulLeftBA (quartetSymModel.E a₁ * b) (centerA a₂)) (.base 1))) +
        (φ (ket (.base (quartetSymModel.E ((mulRightBA (centerA a₁) b).val * ιA 1 * a₂)))) +
          φ (ket (.consA (centerA ((mulRightBA (centerA a₁) b).val * ιA 1 * a₂)) (.base 1)))) =
        φ (ket (.base (quartetSymModel.E (a₁ * ιA b * a₂)))) +
          φ (ket (.consA (centerA (a₁ * ιA b * a₂)) (.base 1))) := by
      dsimp only [φ]; rw [hb2, hc2]; abel
    exact hL.trans hR.symm
  | consA a' t =>
    cases t with
    | base b =>
      simp only [rhoAMon_base, rhoAMon_consA_base, lambdaAMon_base, lambdaAMon_consA, map_add,
        lambdaA_ket, rhoA_ket, tailSToAlt, actTailS]
      have hE1 : quartetSymModel.E (a₁ * a'.val * ιA b * a₂) =
          quartetSymModel.E a₁ * quartetSymModel.E (a'.val * ιA b * a₂) +
            quartetSymModel.E (a₁ * (centerA (a'.val * ιA b * a₂)).val) * 1 := by
        rw [mul_one, centerA_val, mul_sub, EA_sub, EA_mul_right,
          show a₁ * (a'.val * ιA b * a₂) = a₁ * a'.val * ιA b * a₂ by simp only [mul_assoc]]
        ring
      have hE2 : quartetSymModel.E (a₁ * a'.val * ιA b * a₂) =
          quartetSymModel.E ((centerA (a₁ * a'.val)).val * ιA b * a₂) +
            quartetSymModel.E (a₁ * a'.val) * b * quartetSymModel.E a₂ := by
        rw [centerA_val, sub_mul, sub_mul, EA_sub, EA_mul_left3, EA_mul_left]
        ring
      have hC1 : centerA (a₁ * a'.val * ιA b * a₂) =
          ⟨(mulRightBA (centerA a₁) (quartetSymModel.E (a'.val * ιA b * a₂))).val +
            (centerA (a₁ * (centerA (a'.val * ιA b * a₂)).val)).val, by
            rw [EA_add, (mulRightBA _ _).property, (centerA _).property, add_zero]⟩ := by
        have e : quartetSymModel.E (a₁ * (a'.val * ιA b * a₂ -
            ιA (quartetSymModel.E (a'.val * ιA b * a₂)))) =
            quartetSymModel.E (a₁ * a'.val * ιA b * a₂) -
                quartetSymModel.E a₁ * quartetSymModel.E (a'.val * ιA b * a₂) := by
          have h' : quartetSymModel.E (a₁ * a'.val * ιA b * a₂) =
              quartetSymModel.E a₁ * quartetSymModel.E (a'.val * ιA b * a₂) +
              quartetSymModel.E (a₁ * (a'.val * ιA b * a₂ -
                  ιA (quartetSymModel.E (a'.val * ιA b * a₂)))) * 1 := hE1
          rw [h']; ring
        apply Subtype.ext
        simp only [mulRightBA_val, centerA_val]
        rw [e]
        simp only [ιA_sub, ιA_mul, sub_mul, mul_sub, mul_assoc]
        abel
      have hC2 : centerA (a₁ * a'.val * ιA b * a₂) =
          ⟨(centerA ((centerA (a₁ * a'.val)).val * ιA b * a₂)).val +
            (mulLeftBA (quartetSymModel.E (a₁ * a'.val) * b) (centerA a₂)).val, by
            rw [EA_add, (centerA _).property, (mulLeftBA _ _).property, add_zero]⟩ := by
        have e : quartetSymModel.E ((a₁ * a'.val -
            ιA (quartetSymModel.E (a₁ * a'.val))) * ιA b * a₂) =
            quartetSymModel.E (a₁ * a'.val * ιA b * a₂) -
                quartetSymModel.E (a₁ * a'.val) * b * quartetSymModel.E a₂ := by
          have h' : quartetSymModel.E (a₁ * a'.val * ιA b * a₂) =
              quartetSymModel.E ((a₁ * a'.val - ιA (quartetSymModel.E (a₁ * a'.val))) * ιA b * a₂) +
                quartetSymModel.E (a₁ * a'.val) * b * quartetSymModel.E a₂ := hE2
          rw [h']; ring
        apply Subtype.ext
        simp only [mulLeftBA_val, centerA_val]
        rw [e]
        simp only [ιA_sub, ιA_mul, sub_mul, mul_sub, mul_assoc]
        abel
      intro u
      have hb1 := equivV_base_add (quartetSymModel.E a₁ * quartetSymModel.E (a'.val * ιA b * a₂))
        (quartetSymModel.E (a₁ * (centerA (a'.val * ιA b * a₂)).val) * 1) u
      have hb2 := equivV_base_add (quartetSymModel.E ((centerA (a₁ * a'.val)).val * ιA b * a₂))
        (quartetSymModel.E (a₁ * a'.val) * b * quartetSymModel.E a₂) u
      have hc1 := equivV_consA_add
        (mulRightBA (centerA a₁) (quartetSymModel.E (a'.val * ιA b * a₂)))
        (centerA (a₁ * (centerA (a'.val * ιA b * a₂)).val)) (.base 1) u
      have hc2 := equivV_consA_add
        (centerA ((centerA (a₁ * a'.val)).val * ιA b * a₂))
        (mulLeftBA (quartetSymModel.E (a₁ * a'.val) * b) (centerA a₂)) (.base 1) u
      rw [← hE1] at hb1; rw [← hE2] at hb2
      rw [← hC1] at hc1; rw [← hC2] at hc2
      simp only [map_add, LinearMap.add_apply] at hb1 hb2 hc1 hc2 ⊢
      let φ : AltVec → B := fun v => bip 1 v (ket u)
      have hL : φ (ket (.base (quartetSymModel.E a₁ * quartetSymModel.E (a'.val * ιA b * a₂)))) +
          φ (ket (.consA (mulRightBA (centerA a₁) (quartetSymModel.E (a'.val * ιA b * a₂)))
            (.base 1))) +
          (φ (ket (.consA (centerA (a₁ * (centerA (a'.val * ιA b * a₂)).val)) (.base 1))) +
            φ (ket (.base (quartetSymModel.E (a₁ * (centerA (a'.val * ιA b * a₂)).val) * 1)))) =
          φ (ket (.base (quartetSymModel.E (a₁ * a'.val * ιA b * a₂)))) +
            φ (ket (.consA (centerA (a₁ * a'.val * ιA b * a₂)) (.base 1))) := by
        dsimp only [φ]; rw [hb1, hc1]; abel
      have hR : φ (ket (.base (quartetSymModel.E ((centerA (a₁ * a'.val)).val * ιA b * a₂)))) +
          φ (ket (.consA (centerA ((centerA (a₁ * a'.val)).val * ιA b * a₂)) (.base 1))) +
          (φ (ket (.base (quartetSymModel.E (a₁ * a'.val) * b * quartetSymModel.E a₂))) +
            φ (ket (.consA (mulLeftBA (quartetSymModel.E (a₁ * a'.val) * b) (centerA a₂))
              (.base 1)))) =
          φ (ket (.base (quartetSymModel.E (a₁ * a'.val * ιA b * a₂)))) +
            φ (ket (.consA (centerA (a₁ * a'.val * ιA b * a₂)) (.base 1))) := by
        dsimp only [φ]; rw [hb2, hc2]; abel
      exact hL.trans hR.symm
    | consS f t' =>
      simp only [rhoAMon_consA_consS, rhoAMon_consS, lambdaAMon_consA, map_add, lambdaA_ket,
        rhoA_ket, tailSToAlt, actTailS,
        rhoConsSA_mulBS]
      intro u
      simp only [map_add, LinearMap.add_apply]
      abel
  | consS f t =>
    simp only [rhoAMon_consA_consS, rhoAMon_consS, lambdaAMon_consS, map_add, lambdaA_ket,
      rhoA_ket, rhoConsSA_mulBS]
    intro u
    simp only [map_add, LinearMap.add_apply]
    abel

lemma lambdaS_rhoS_comm_ket (f₁ f₂ : MelAlg) (w : AltMon) :
    EquivV (lambdaS f₁ (rhoS f₂ (ket w))) (rhoS f₂ (lambdaS f₁ (ket w))) := by
  rw [lambdaS_ket, rhoS_ket]
  cases w with
  | base b =>
    simp only [rhoSMon_base, rhoSMon_consS_base, lambdaSMon_base, lambdaSMon_consS, map_add,
      lambdaS_ket, rhoS_ket, tailAToAlt, actTailA]
    have hE1 : melExpect (f₁ * melBaseEmbed b * f₂) =
        melExpect f₁ * (b * melExpect f₂) +
          melExpect (f₁ * (mulBS b (centerS f₂)).val) * 1 := by
      rw [mul_one, mulBS_val, centerS_val]
      have h1 : f₁ * (melBaseEmbed b * (f₂ - melBaseEmbed (melExpect f₂))) =
          f₁ * melBaseEmbed b * f₂ - melBaseEmbed (b * melExpect f₂) * f₁ := by
        rw [map_mul melBaseEmbed]; ring
      rw [h1, map_sub, melExpect_mul_iota]; ring
    have hE2 : melExpect (f₁ * melBaseEmbed b * f₂) =
        melExpect f₁ * b * melExpect f₂ +
          melExpect ((mulBS b (centerS f₁)).val * melBaseEmbed 1 * f₂) := by
      rw [map_one, mul_one, mulBS_val, centerS_val]
      have h1 : melBaseEmbed b * (f₁ - melBaseEmbed (melExpect f₁)) * f₂ =
          f₁ * melBaseEmbed b * f₂ - melBaseEmbed (melExpect f₁ * b) * f₂ := by
        rw [map_mul melBaseEmbed]; ring
      rw [h1, map_sub, melExpect_mul_iota]; ring
    have hC1 : centerS (f₁ * melBaseEmbed b * f₂) =
        ⟨(mulBS (b * melExpect f₂) (centerS f₁)).val +
          (centerS (f₁ * (mulBS b (centerS f₂)).val)).val, by
          rw [map_add, (mulBS _ _).property, (centerS _).property, add_zero]⟩ := by
      apply Subtype.ext
      simp only [mulBS_val, centerS_val]
      have h1 : f₁ * (melBaseEmbed b * (f₂ - melBaseEmbed (melExpect f₂))) =
          f₁ * melBaseEmbed b * f₂ - melBaseEmbed (b * melExpect f₂) * f₁ := by
        rw [map_mul melBaseEmbed]; ring
      rw [h1, map_sub, melExpect_mul_iota]
      simp only [map_sub melBaseEmbed, map_mul melBaseEmbed]; ring
    have hC2 : centerS (f₁ * melBaseEmbed b * f₂) =
        ⟨(mulBS (melExpect f₁ * b) (centerS f₂)).val +
          (centerS ((mulBS b (centerS f₁)).val * melBaseEmbed 1 * f₂)).val, by
          rw [map_add, (mulBS _ _).property, (centerS _).property, add_zero]⟩ := by
      apply Subtype.ext
      simp only [mulBS_val, centerS_val, map_one, mul_one]
      have h1 : melBaseEmbed b * (f₁ - melBaseEmbed (melExpect f₁)) * f₂ =
          f₁ * melBaseEmbed b * f₂ - melBaseEmbed (melExpect f₁ * b) * f₂ := by
        rw [map_mul melBaseEmbed]; ring
      rw [h1, map_sub, melExpect_mul_iota]
      simp only [map_sub melBaseEmbed, map_mul melBaseEmbed]; ring
    intro u
    have hb1 := equivV_base_add (melExpect f₁ * (b * melExpect f₂))
      (melExpect (f₁ * (mulBS b (centerS f₂)).val) * 1) u
    have hb2 := equivV_base_add (melExpect f₁ * b * melExpect f₂)
      (melExpect ((mulBS b (centerS f₁)).val * melBaseEmbed 1 * f₂)) u
    have hc1 := equivV_consS_add (mulBS (b * melExpect f₂) (centerS f₁))
      (centerS (f₁ * (mulBS b (centerS f₂)).val)) (.base 1) u
    have hc2 := equivV_consS_add (mulBS (melExpect f₁ * b) (centerS f₂))
      (centerS ((mulBS b (centerS f₁)).val * melBaseEmbed 1 * f₂)) (.base 1) u
    rw [← hE1] at hb1; rw [← hE2] at hb2
    rw [← hC1] at hc1; rw [← hC2] at hc2
    simp only [map_add, LinearMap.add_apply] at hb1 hb2 hc1 hc2 ⊢
    let φ : AltVec → B := fun v => bip 1 v (ket u)
    have hL : φ (ket (.base (melExpect f₁ * (b * melExpect f₂)))) +
        φ (ket (.consS (mulBS (b * melExpect f₂) (centerS f₁)) (.base 1))) +
        (φ (ket (.consS (centerS (f₁ * (mulBS b (centerS f₂)).val)) (.base 1))) +
          φ (ket (.base (melExpect (f₁ * (mulBS b (centerS f₂)).val) * 1)))) =
        φ (ket (.base (melExpect (f₁ * melBaseEmbed b * f₂)))) +
          φ (ket (.consS (centerS (f₁ * melBaseEmbed b * f₂)) (.base 1))) := by
      dsimp only [φ]; rw [hb1, hc1]; abel
    have hR : φ (ket (.base (melExpect f₁ * b * melExpect f₂))) +
        φ (ket (.consS (mulBS (melExpect f₁ * b) (centerS f₂)) (.base 1))) +
        (φ (ket (.base (melExpect ((mulBS b (centerS f₁)).val * melBaseEmbed 1 * f₂)))) +
          φ (ket (.consS (centerS ((mulBS b (centerS f₁)).val * melBaseEmbed 1 * f₂))
            (.base 1)))) =
        φ (ket (.base (melExpect (f₁ * melBaseEmbed b * f₂)))) +
          φ (ket (.consS (centerS (f₁ * melBaseEmbed b * f₂)) (.base 1))) := by
      dsimp only [φ]; rw [hb2, hc2]; abel
    exact hL.trans hR.symm
  | consS f' t =>
    cases t with
    | base b =>
      simp only [rhoSMon_base, rhoSMon_consS_base, lambdaSMon_base, lambdaSMon_consS, map_add,
        lambdaS_ket, rhoS_ket, tailAToAlt, actTailA]
      have hE1 : melExpect (f₁ * f'.val * melBaseEmbed b * f₂) =
          melExpect f₁ * melExpect (f'.val * melBaseEmbed b * f₂) +
            melExpect (f₁ * (centerS (f'.val * melBaseEmbed b * f₂)).val) * 1 := by
        rw [mul_one, centerS_val, mul_sub, map_sub, melExpect_iota_mul, mul_assoc, mul_assoc]
        ring_nf
      have hE2 : melExpect (f₁ * f'.val * melBaseEmbed b * f₂) =
          melExpect ((centerS (f₁ * f'.val)).val * melBaseEmbed b * f₂) +
            melExpect (f₁ * f'.val) * b * melExpect f₂ := by
        rw [centerS_val]
        have h1 : (f₁ * f'.val - melBaseEmbed (melExpect (f₁ * f'.val))) * melBaseEmbed b * f₂ =
            f₁ * f'.val * melBaseEmbed b * f₂ -
              melBaseEmbed (melExpect (f₁ * f'.val) * b) * f₂ := by
          rw [map_mul melBaseEmbed]; ring
        rw [h1, map_sub, melExpect_mul_iota]; ring
      have hC1 : centerS (f₁ * f'.val * melBaseEmbed b * f₂) =
          ⟨(mulBS (melExpect (f'.val * melBaseEmbed b * f₂)) (centerS f₁)).val +
            (centerS (f₁ * (centerS (f'.val * melBaseEmbed b * f₂)).val)).val, by
            rw [map_add, (mulBS _ _).property, (centerS _).property, add_zero]⟩ := by
        apply Subtype.ext
        simp only [mulBS_val, centerS_val, mul_sub, map_sub, melExpect_iota_mul, map_mul, mul_assoc]
        ring
      have hC2 : centerS (f₁ * f'.val * melBaseEmbed b * f₂) =
          ⟨(centerS ((centerS (f₁ * f'.val)).val * melBaseEmbed b * f₂)).val +
            (mulBS (melExpect (f₁ * f'.val) * b) (centerS f₂)).val, by
            rw [map_add, (centerS _).property, (mulBS _ _).property, add_zero]⟩ := by
        apply Subtype.ext
        simp only [mulBS_val, centerS_val]
        have h1 : (f₁ * f'.val - melBaseEmbed (melExpect (f₁ * f'.val))) * melBaseEmbed b * f₂ =
            f₁ * f'.val * melBaseEmbed b * f₂ -
              melBaseEmbed (melExpect (f₁ * f'.val) * b) * f₂ := by
          rw [map_mul melBaseEmbed]; ring
        rw [h1, map_sub, melExpect_mul_iota]
        simp only [map_sub melBaseEmbed, map_mul melBaseEmbed]; ring
      intro u
      have hb1 := equivV_base_add (melExpect f₁ * melExpect (f'.val * melBaseEmbed b * f₂))
        (melExpect (f₁ * (centerS (f'.val * melBaseEmbed b * f₂)).val) * 1) u
      have hb2 := equivV_base_add
        (melExpect ((centerS (f₁ * f'.val)).val * melBaseEmbed b * f₂))
        (melExpect (f₁ * f'.val) * b * melExpect f₂) u
      have hc1 := equivV_consS_add
        (mulBS (melExpect (f'.val * melBaseEmbed b * f₂)) (centerS f₁))
        (centerS (f₁ * (centerS (f'.val * melBaseEmbed b * f₂)).val)) (.base 1) u
      have hc2 := equivV_consS_add
        (centerS ((centerS (f₁ * f'.val)).val * melBaseEmbed b * f₂))
        (mulBS (melExpect (f₁ * f'.val) * b) (centerS f₂)) (.base 1) u
      rw [← hE1] at hb1; rw [← hE2] at hb2
      rw [← hC1] at hc1; rw [← hC2] at hc2
      simp only [map_add, LinearMap.add_apply] at hb1 hb2 hc1 hc2 ⊢
      let φ : AltVec → B := fun v => bip 1 v (ket u)
      have hL : φ (ket (.base (melExpect f₁ * melExpect (f'.val * melBaseEmbed b * f₂)))) +
          φ (ket (.consS (mulBS (melExpect (f'.val * melBaseEmbed b * f₂)) (centerS f₁))
            (.base 1))) +
          (φ (ket (.consS (centerS (f₁ * (centerS (f'.val * melBaseEmbed b * f₂)).val))
            (.base 1))) +
            φ (ket (.base (melExpect (f₁ * (centerS (f'.val * melBaseEmbed b * f₂)).val) * 1)))) =
          φ (ket (.base (melExpect (f₁ * f'.val * melBaseEmbed b * f₂)))) +
            φ (ket (.consS (centerS (f₁ * f'.val * melBaseEmbed b * f₂)) (.base 1))) := by
        dsimp only [φ]; rw [hb1, hc1]; abel
      have hR : φ (ket (.base (melExpect ((centerS (f₁ * f'.val)).val * melBaseEmbed b * f₂)))) +
          φ (ket (.consS (centerS ((centerS (f₁ * f'.val)).val * melBaseEmbed b * f₂))
            (.base 1))) +
          (φ (ket (.base (melExpect (f₁ * f'.val) * b * melExpect f₂))) +
            φ (ket (.consS (mulBS (melExpect (f₁ * f'.val) * b) (centerS f₂)) (.base 1)))) =
          φ (ket (.base (melExpect (f₁ * f'.val * melBaseEmbed b * f₂)))) +
            φ (ket (.consS (centerS (f₁ * f'.val * melBaseEmbed b * f₂)) (.base 1))) := by
        dsimp only [φ]; rw [hb2, hc2]; abel
      exact hL.trans hR.symm
    | consA a t' =>
      simp only [rhoSMon_consS_consA, rhoSMon_consA, lambdaSMon_consS, map_add, lambdaS_ket,
        rhoS_ket, tailAToAlt, actTailA,
        rhoConsAS_mulLeftBA]
      intro u
      simp only [map_add, LinearMap.add_apply]
      abel
  | consA a t =>
    simp only [rhoSMon_consS_consA, rhoSMon_consA, lambdaSMon_consA, map_add, lambdaS_ket,
      rhoS_ket, rhoConsAS_mulLeftBA]
    intro u
    simp only [map_add, LinearMap.add_apply]
    abel

lemma lambdaA_rhoS_comm_ket (a : A) (f : MelAlg) (w : AltMon) :
    EquivV (lambdaA a (rhoS f (ket w))) (rhoS f (lambdaA a (ket w))) := by
  rw [lambdaA_ket, rhoS_ket]
  cases w with
  | base b =>
    simp only [rhoSMon_base, rhoSMon_consA, lambdaAMon_base, lambdaAMon_consS, map_add,
      lambdaA_ket, rhoS_ket, rhoConsAS_base]
    have hbal := equivV_consA_balance (centerA a) b (.consS (centerS f) (.base 1))
    have hmulA : mulRightBA (mulRightBA (centerA a) b) (1 * melExpect f) =
        mulRightBA (centerA a) (b * melExpect f) := by
      apply Subtype.ext; simp [mulRightBA, ιA_mul, mul_assoc]
    have hmulA1 : mulRightBA (mulRightBA (centerA a) b) 1 = mulRightBA (centerA a) b := by
      apply Subtype.ext; simp [mulRightBA, ιA_one]
    have hmulS : mulBS (quartetSymModel.E a) (mulBS b (centerS f)) =
        mulBS (quartetSymModel.E a * b) (centerS f) := mulBS_assoc _ _ _
    rw [hmulA, hmulA1, hmulS, mul_assoc (quartetSymModel.E a) b]
    intro u
    have hb := hbal u
    simp only [actTailS, map_add, LinearMap.add_apply] at hb ⊢
    rw [← hb]
    abel
  | consA a' t =>
    cases t with
    | base b =>
      simp only [rhoSMon_base, rhoSMon_consA, lambdaAMon_consA, rhoConsAS_base, map_add,
        lambdaA_ket, rhoS_ket, tailSToAlt,
        actTailS]
      have hbal1 := equivV_consA_balance (centerA (a * a'.val)) b (.consS (centerS f) (.base 1))
      have hE1 : quartetSymModel.E (a * (mulRightBA a' (b * melExpect f)).val) * 1 =
          quartetSymModel.E (a * a'.val) * b * melExpect f := by
        rw [mul_one, mulRightBA_val, ← mul_assoc, EA_mul_right, mul_assoc]
      have hE2 : quartetSymModel.E (a * (mulRightBA a' b).val) =
          quartetSymModel.E (a * a'.val) * b := by
        rw [mulRightBA_val, ← mul_assoc, EA_mul_right]
      have hC1 : centerA (a * (mulRightBA a' (b * melExpect f)).val) =
          mulRightBA (centerA (a * a'.val)) (b * melExpect f) := by
        apply Subtype.ext
        simp only [mulRightBA_val, centerA_val, ← mul_assoc, EA_mul_right, ιA_mul, sub_mul]
      have hC2 : centerA (a * (mulRightBA a' b).val) = mulRightBA (centerA (a * a'.val)) b := by
        apply Subtype.ext
        simp only [mulRightBA_val, centerA_val, ← mul_assoc, EA_mul_right, ιA_mul, sub_mul]
      rw [hE1, hE2, hC1, hC2]
      intro u
      have hb := hbal1 u
      simp only [actTailS, map_add, LinearMap.add_apply] at hb ⊢
      abel
    | consS f' t' =>
      cases t' with
      | base b =>
        simp only [rhoSMon_consS_base, rhoSMon_consA, lambdaAMon_consA, rhoConsAS_consS_base,
          map_add, lambdaA_ket, rhoS_ket, tailSToAlt,
          actTailS]
        have hE1 :
            quartetSymModel.E
              (a * (mulRightBA a' (melExpect (f'.val * melBaseEmbed b * f))).val) * 1 =
            melExpect ((mulBS (quartetSymModel.E (a * a'.val)) f').val * melBaseEmbed b * f) := by
          rw [mul_one, mulRightBA_val, mulBS_val, ← mul_assoc, EA_mul_right,
            mul_assoc (melBaseEmbed _),
            mul_assoc (melBaseEmbed _), melExpect_mul_iota]
        have hC1 : centerA (a * (mulRightBA a' (melExpect (f'.val * melBaseEmbed b * f))).val) =
            mulRightBA (centerA (a * a'.val)) (melExpect (f'.val * melBaseEmbed b * f)) := by
          apply Subtype.ext
          simp only [mulRightBA_val, centerA_val, ← mul_assoc, EA_mul_right, ιA_mul, sub_mul]
        have hS1 : mulBS (quartetSymModel.E (a * a'.val)) (centerS (f'.val * melBaseEmbed b * f)) =
            centerS ((mulBS (quartetSymModel.E (a * a'.val)) f').val * melBaseEmbed b * f) := by
          apply Subtype.ext
          simp only [mulBS_val, centerS_val, mul_assoc (melBaseEmbed _), melExpect_mul_iota,
            map_mul melBaseEmbed]
          ring
        rw [hE1, hC1, hS1]
        intro u
        simp only [map_add, LinearMap.add_apply]
        abel
      | consA a'' t'' =>
        simp only [rhoSMon_consS_consA, rhoSMon_consA, lambdaAMon_consA, rhoConsAS_consS_consA,
          map_add, lambdaA_ket, rhoS_ket, tailSToAlt,
          actTailS]
        intro u
        simp only [map_add, LinearMap.add_apply]
        abel
  | consS f' t =>
    cases t with
    | base b =>
      simp only [rhoSMon_consS_base, rhoSMon_consA, lambdaAMon_base, lambdaAMon_consS, map_add,
        lambdaA_ket, rhoS_ket]
      have hE1 : quartetSymModel.E a * melExpect (f'.val * melBaseEmbed b * f) =
          melExpect ((mulBS (quartetSymModel.E a) f').val * melBaseEmbed b * f) := by
        rw [mulBS_val, mul_assoc (melBaseEmbed _), mul_assoc (melBaseEmbed _), melExpect_mul_iota]
      have hS1 : mulBS (quartetSymModel.E a) (centerS (f'.val * melBaseEmbed b * f)) =
          centerS ((mulBS (quartetSymModel.E a) f').val * melBaseEmbed b * f) := by
        apply Subtype.ext
        simp only [mulBS_val, centerS_val, mul_assoc (melBaseEmbed _), melExpect_mul_iota,
          map_mul melBaseEmbed]
        ring
      rw [hE1, hS1]
      intro u
      simp only [rhoConsAS_consS_base, map_add, LinearMap.add_apply]
      abel
    | consA a' t' =>
      simp only [rhoSMon_consS_consA, rhoSMon_consA, lambdaAMon_consS, map_add, lambdaA_ket,
        rhoS_ket]
      intro u
      simp only [map_add, LinearMap.add_apply,
        rhoConsAS_consS_consA]
      abel

lemma lambdaS_rhoA_comm_ket (f : MelAlg) (a : A) (w : AltMon) :
    EquivV (lambdaS f (rhoA a (ket w))) (rhoA a (lambdaS f (ket w))) := by
  rw [lambdaS_ket, rhoA_ket]
  cases w with
  | base b =>
    simp only [rhoAMon_base, rhoAMon_consS, lambdaSMon_base, lambdaSMon_consA, map_add,
      lambdaS_ket, rhoA_ket, rhoConsSA_base]
    have hbal := equivV_consS_balance (centerS f) b (.consA (centerA a) (.base 1))
    have hmulS : mulBS (1 * quartetSymModel.E a) (mulBS b (centerS f)) =
        mulBS (b * quartetSymModel.E a) (centerS f) := by
      rw [mulBS_assoc, one_mul, mul_comm]
    have hmulS1 : mulBS 1 (mulBS b (centerS f)) = mulBS b (centerS f) := by
      rw [mulBS_assoc, one_mul]
    have hmulA : mulLeftBA (melExpect f) (mulLeftBA b (centerA a)) =
        mulLeftBA (melExpect f * b) (centerA a) := by
      apply Subtype.ext; simp [mulLeftBA, ιA_mul, mul_assoc]
    rw [hmulS, hmulS1, hmulA, mul_assoc (melExpect f) b]
    intro u
    have hb := hbal u
    simp only [actTailA, map_add, LinearMap.add_apply] at hb ⊢
    rw [← hb]
    abel
  | consS f' t =>
    cases t with
    | base b =>
      simp only [rhoAMon_base, rhoAMon_consS, lambdaSMon_consS, rhoConsSA_base, map_add,
        lambdaS_ket, rhoA_ket, tailAToAlt,
        actTailA]
      have hbal1 := equivV_consS_balance (centerS (f * f'.val)) b (.consA (centerA a) (.base 1))
      have hE1 : melExpect (f * (mulBS (b * quartetSymModel.E a) f').val) * 1 =
          melExpect (f * f'.val) * b * quartetSymModel.E a := by
        rw [mul_one, mulBS_val]
        have h : f * (melBaseEmbed (b * quartetSymModel.E a) * f'.val) =
            melBaseEmbed (b * quartetSymModel.E a) * (f * f'.val) := by ring
        rw [h, melExpect_mul_iota]; ring
      have hE2 : melExpect (f * (mulBS b f').val) = melExpect (f * f'.val) * b := by
        rw [mulBS_val]
        have h : f * (melBaseEmbed b * f'.val) = melBaseEmbed b * (f * f'.val) := by ring
        rw [h, melExpect_mul_iota]; ring
      have hC1 : centerS (f * (mulBS (b * quartetSymModel.E a) f').val) =
          mulBS (b * quartetSymModel.E a) (centerS (f * f'.val)) := by
        apply Subtype.ext
        simp only [mulBS_val, centerS_val]
        have h : f * (melBaseEmbed (b * quartetSymModel.E a) * f'.val) =
            melBaseEmbed (b * quartetSymModel.E a) * (f * f'.val) := by ring
        rw [h, melExpect_mul_iota]; simp only [map_mul melBaseEmbed]; ring
      have hC2 : centerS (f * (mulBS b f').val) = mulBS b (centerS (f * f'.val)) := by
        apply Subtype.ext
        simp only [mulBS_val, centerS_val]
        have h : f * (melBaseEmbed b * f'.val) = melBaseEmbed b * (f * f'.val) := by ring
        rw [h, melExpect_mul_iota]; simp only [map_mul melBaseEmbed]; ring
      rw [hE1, hE2, hC1, hC2]
      intro u
      have hb := hbal1 u
      simp only [actTailA, map_add, LinearMap.add_apply] at hb ⊢
      abel
    | consA a' t' =>
      cases t' with
      | base b =>
        simp only [rhoAMon_consA_base, rhoAMon_consS, lambdaSMon_consS, rhoConsSA_consA_base,
          map_add, lambdaS_ket, rhoA_ket, tailAToAlt,
          actTailA]
        have hE1 : melExpect (f * (mulBS (quartetSymModel.E (a'.val * ιA b * a)) f').val) * 1 =
            quartetSymModel.E ((mulLeftBA (melExpect (f * f'.val)) a').val * ιA b * a) := by
          rw [mul_one, mulBS_val, mulLeftBA_val, mul_assoc (ιA _), mul_assoc (ιA _), EA_mul_left]
          have h : f * (melBaseEmbed (quartetSymModel.E (a'.val * ιA b * a)) * f'.val) =
              melBaseEmbed (quartetSymModel.E (a'.val * ιA b * a)) * (f * f'.val) := by ring
          rw [h, melExpect_mul_iota, mul_comm]
        have hC1 : centerS (f * (mulBS (quartetSymModel.E (a'.val * ιA b * a)) f').val) =
            mulBS (quartetSymModel.E (a'.val * ιA b * a)) (centerS (f * f'.val)) := by
          apply Subtype.ext
          simp only [mulBS_val, centerS_val]
          have h : f * (melBaseEmbed (quartetSymModel.E (a'.val * ιA b * a)) * f'.val) =
              melBaseEmbed (quartetSymModel.E (a'.val * ιA b * a)) * (f * f'.val) := by ring
          rw [h, melExpect_mul_iota]; simp only [map_mul melBaseEmbed]; ring
        have hA1 : mulLeftBA (melExpect (f * f'.val)) (centerA (a'.val * ιA b * a)) =
            centerA ((mulLeftBA (melExpect (f * f'.val)) a').val * ιA b * a) := by
          apply Subtype.ext
          simp only [mulLeftBA_val, centerA_val, mul_assoc (ιA _), EA_mul_left, ιA_mul, mul_sub]
        rw [hE1, hC1, hA1]
        intro u
        simp only [map_add, LinearMap.add_apply]
        abel
      | consS f'' t'' =>
        simp only [rhoAMon_consA_consS, rhoAMon_consS, lambdaSMon_consS, rhoConsSA_consA_consS,
          map_add, lambdaS_ket, rhoA_ket, tailAToAlt,
          actTailA]
        intro u
        simp only [map_add, LinearMap.add_apply]
        abel
  | consA a' t =>
    cases t with
    | base b =>
      simp only [rhoAMon_consA_base, rhoAMon_consS, lambdaSMon_base, lambdaSMon_consA, map_add,
        lambdaS_ket, rhoA_ket]
      have hE1 : melExpect f * quartetSymModel.E (a'.val * ιA b * a) =
          quartetSymModel.E ((mulLeftBA (melExpect f) a').val * ιA b * a) := by
        rw [mulLeftBA_val, mul_assoc (ιA _), mul_assoc (ιA _), EA_mul_left]
      have hA1 : mulLeftBA (melExpect f) (centerA (a'.val * ιA b * a)) =
          centerA ((mulLeftBA (melExpect f) a').val * ιA b * a) := by
        apply Subtype.ext
        simp only [mulLeftBA_val, centerA_val, mul_assoc (ιA _), EA_mul_left, ιA_mul, mul_sub]
      rw [hE1, hA1]
      intro u
      simp only [rhoConsSA_consA_base, map_add, LinearMap.add_apply]
      abel
    | consS f' t' =>
      simp only [rhoAMon_consA_consS, rhoAMon_consS, lambdaSMon_consA, map_add, lambdaS_ket,
        rhoA_ket]
      intro u
      simp only [map_add, LinearMap.add_apply,
        rhoConsSA_consA_consS]
      abel

end AlternatingPreHilbert

/-! ## Section 4: Hilbert completion, concrete Banach algebra `Row5AmalgAlg`, and axioms -/

section ConcreteAmalgModel

lemma pairV_cauchy_schwarz (x y : AltVec) :
    |pairV x y| ^ 2 ≤ pairV x x * pairV y y := by
  let P : PreInnerProductSpace.Core ℝ AltVec :=
    { inner := fun u v => pairV u v
      conj_inner_symm := fun u v => pairV_symm v u
      re_inner_nonneg := pairV_nonneg
      add_left := fun u v z => by rw [map_add]; rfl
      smul_left := fun u v r => by rw [map_smul]; rfl }
  have h := InnerProductSpace.Core.inner_mul_inner_self_le (c := P) x y
  change |pairV x y| * |pairV y x| ≤ _ at h
  rw [pairV_symm y x, ← sq] at h
  exact h

/-- Radical of the scalar pairing `pairV` on `AltVec`. -/
def nullV : Submodule ℝ AltVec := pairV.ker

lemma mem_nullV (x : AltVec) : x ∈ nullV ↔ pairV x x = 0 := by
  constructor
  · intro hx
    exact DFunLike.congr_fun (LinearMap.mem_ker.mp hx : pairV x = 0) x
  · intro hx
    apply LinearMap.mem_ker.mpr
    refine LinearMap.ext fun y => ?_
    change pairV x y = 0
    have h := pairV_cauchy_schwarz x y
    rw [hx, zero_mul, sq_abs] at h
    exact sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _))

lemma sub_mem_nullV_of_equivV {u v : AltVec} (h : EquivV u v) : u - v ∈ nullV := by
  rw [mem_nullV, map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply,
    equivV_imp_pairV h u, equivV_imp_pairV h v, sub_self, sub_self, sub_self]

lemma lambdaA_mem_nullV (a : A) {x : AltVec} (hx : x ∈ nullV) :
    lambdaA a x ∈ nullV := by
  rw [mem_nullV] at hx ⊢
  exact le_antisymm ((pairV_lambdaA_le a x).trans_eq (by rw [hx, mul_zero])) (pairV_nonneg _)

lemma lambdaS_mem_nullV (f : MelAlg) {x : AltVec} (hx : x ∈ nullV) :
    lambdaS f x ∈ nullV := by
  rw [mem_nullV] at hx ⊢
  exact le_antisymm ((pairV_lambdaS_le f x).trans_eq (by rw [hx, mul_zero])) (pairV_nonneg _)

/-- Algebraic quotient of `AltVec` by the radical `nullV`, as a type synonym so that its
normed and inner product structures do not compete with the generic quotient instances. -/
def Row5PreH : Type := AltVec ⧸ nullV

section Row5PreHInstances

/-! The algebraic structure of `Row5PreH` is only used locally to build its inner product; outside
this section every instance on `Row5PreH` factors through the normed group below. -/

local instance : AddCommGroup Row5PreH := Submodule.Quotient.addCommGroup nullV

local instance : Module ℝ Row5PreH := Submodule.Quotient.module nullV

def row5QuotPair : Row5PreH →ₗ[ℝ] Row5PreH →ₗ[ℝ] ℝ :=
  pairV.liftQ₂ nullV nullV le_rfl (by
    intro x hx
    apply LinearMap.mem_ker.mpr
    refine LinearMap.ext fun y => ?_
    exact (pairV_symm y x).trans (DFunLike.congr_fun (LinearMap.mem_ker.mp hx : pairV x = 0) y))

/-- Positive definite inner product core on `Row5PreH`. -/
abbrev row5QuotCore : InnerProductSpace.Core ℝ Row5PreH where
  inner x y := row5QuotPair x y
  conj_inner_symm := by
    intro x y
    induction x using Submodule.Quotient.induction_on with
    | _ u =>
      induction y using Submodule.Quotient.induction_on with
      | _ v => exact pairV_symm v u
  re_inner_nonneg := by
    intro x
    induction x using Submodule.Quotient.induction_on with
    | _ u => exact pairV_nonneg u
  add_left x y z := by rw [map_add]; rfl
  smul_left x y r := by rw [map_smul]; rfl
  definite := by
    intro x
    induction x using Submodule.Quotient.induction_on with
    | _ u => exact fun h => (Submodule.Quotient.mk_eq_zero _).mpr ((mem_nullV u).mpr h)

/-- Normed group on `Row5PreH` built from the seminormed group underlying
`InnerProductSpace.ofCore`, so that both instances share the same topology. -/
instance : NormedAddCommGroup Row5PreH :=
  letI := InnerProductSpace.Core.toSeminormedAddCommGroup (c := row5QuotCore.toCore)
  NormedAddCommGroup.ofSeparation fun x hx => by
    apply row5QuotCore.definite x
    have h0 : Real.sqrt (RCLike.re (row5QuotCore.inner x x)) = 0 := hx
    rw [Real.sqrt_eq_zero (row5QuotCore.re_inner_nonneg x)] at h0
    simpa using h0

instance : InnerProductSpace ℝ Row5PreH :=
  InnerProductSpace.ofCore row5QuotCore.toCore

end Row5PreHInstances

/-- Real Hilbert space of the concrete Row 5 amalgamated free product: the completion of
`Row5PreH`. It is a type synonym carrying only the normed group, inner product and completeness
structures, since the completion of an inner product space otherwise has two `NormedSpace`
instances that agree only after unfolding. -/
def Row5Hilbert : Type := UniformSpace.Completion Row5PreH

instance : NormedAddCommGroup Row5Hilbert :=
  inferInstanceAs (NormedAddCommGroup (UniformSpace.Completion Row5PreH))

instance : InnerProductSpace ℝ Row5Hilbert :=
  inferInstanceAs (InnerProductSpace ℝ (UniformSpace.Completion Row5PreH))

instance : CompleteSpace Row5Hilbert :=
  inferInstanceAs (CompleteSpace (UniformSpace.Completion Row5PreH))

open UniformSpace Completion in
def toPreH : AltVec →ₗ[ℝ] Row5PreH := nullV.mkQ

lemma toPreH_surjective : Function.Surjective toPreH := nullV.mkQ_surjective

lemma inner_toPreH (x y : AltVec) : ⟪toPreH x, toPreH y⟫ = pairV x y := rfl

lemma norm_toPreH_sq (x : AltVec) : ‖toPreH x‖ ^ 2 = pairV x x := by
  rw [← real_inner_self_eq_norm_sq, inner_toPreH]

/-- Canonical dense linear map `AltVec →ₗ[ℝ] Row5Hilbert`. -/
def vecH : AltVec →ₗ[ℝ] Row5Hilbert :=
  (UniformSpace.Completion.toComplL : Row5PreH →L[ℝ] Row5Hilbert).toLinearMap.comp toPreH

lemma dense_vecH : DenseRange vecH :=
  UniformSpace.Completion.denseRange_coe.comp toPreH_surjective.denseRange
    (UniformSpace.Completion.continuous_coe _)

lemma inner_vecH (x y : AltVec) : ⟪vecH x, vecH y⟫ = pairV x y :=
  (UniformSpace.Completion.inner_coe (𝕜 := ℝ) (toPreH x) (toPreH y)).trans (inner_toPreH x y)

lemma norm_vecH_sq (x : AltVec) : ‖vecH x‖ ^ 2 = pairV x x := by
  rw [← real_inner_self_eq_norm_sq, inner_vecH]

lemma vecH_eq_of_equivV {u v : AltVec} (h : EquivV u v) : vecH u = vecH v := by
  rw [← sub_eq_zero, ← map_sub]
  have h0 : toPreH (u - v) = 0 :=
    (Submodule.Quotient.mk_eq_zero nullV).mpr (sub_mem_nullV_of_equivV h)
  change (UniformSpace.Completion.toComplL : Row5PreH →L[ℝ] Row5Hilbert) (toPreH (u - v)) = 0
  rw [h0, map_zero]

lemma ext_vecH {T U : Row5Hilbert →L[ℝ] Row5Hilbert}
    (h : ∀ x : AltVec, T (vecH x) = U (vecH x)) : T = U :=
  ContinuousLinearMap.ext fun z =>
    dense_vecH.induction_on z (isClosed_eq T.continuous U.continuous) h

lemma vecH_lambdaA_one (x : AltVec) : vecH (lambdaA 1 x) = vecH x :=
  vecH_eq_of_equivV (equivV_of_ket (φ := lambdaA 1) (ψ := LinearMap.id) lambdaA_one_equiv_ket x)

lemma vecH_lambdaA_mul (a₁ a₂ : A) (x : AltVec) :
    vecH (lambdaA (a₁ * a₂) x) = vecH (lambdaA a₁ (lambdaA a₂ x)) :=
  (vecH_eq_of_equivV (equivV_of_ket (φ := (lambdaA a₁).comp (lambdaA a₂))
    (ψ := lambdaA (a₁ * a₂)) (lambdaA_mul_equiv_ket a₁ a₂) x)).symm

lemma vecH_lambdaA_smul (r : ℝ) (a : A) (x : AltVec) :
    vecH (lambdaA (r • a) x) = r • vecH (lambdaA a x) := by
  rw [vecH_eq_of_equivV (equivV_of_ket (φ := lambdaA (r • a)) (ψ := r • lambdaA a)
    (lambdaA_smul_equiv_ket r a) x), LinearMap.smul_apply, map_smul]

lemma vecH_lambdaA_add (a₁ a₂ : A) (x : AltVec) :
    vecH (lambdaA (a₁ + a₂) x) = vecH (lambdaA a₁ x) + vecH (lambdaA a₂ x) := by
  rw [vecH_eq_of_equivV (equivV_of_ket (φ := lambdaA (a₁ + a₂)) (ψ := lambdaA a₁ + lambdaA a₂)
    (lambdaA_add_equiv_ket a₁ a₂) x), LinearMap.add_apply, map_add]

lemma vecH_lambdaS_one (x : AltVec) : vecH (lambdaS 1 x) = vecH x :=
  vecH_eq_of_equivV (equivV_of_ket (φ := lambdaS 1) (ψ := LinearMap.id) lambdaS_one_equiv_ket x)

lemma vecH_lambdaS_mul (f₁ f₂ : MelAlg) (x : AltVec) :
    vecH (lambdaS (f₁ * f₂) x) = vecH (lambdaS f₁ (lambdaS f₂ x)) :=
  (vecH_eq_of_equivV (equivV_of_ket (φ := (lambdaS f₁).comp (lambdaS f₂))
    (ψ := lambdaS (f₁ * f₂)) (lambdaS_mul_equiv_ket f₁ f₂) x)).symm

lemma vecH_lambdaS_smul (r : ℝ) (f : MelAlg) (x : AltVec) :
    vecH (lambdaS (r • f) x) = r • vecH (lambdaS f x) := by
  rw [vecH_eq_of_equivV (equivV_of_ket (φ := lambdaS (r • f)) (ψ := r • lambdaS f)
    (lambdaS_smul_equiv_ket r f) x), LinearMap.smul_apply, map_smul]

lemma vecH_lambdaS_add (f₁ f₂ : MelAlg) (x : AltVec) :
    vecH (lambdaS (f₁ + f₂) x) = vecH (lambdaS f₁ x) + vecH (lambdaS f₂ x) := by
  rw [vecH_eq_of_equivV (equivV_of_ket (φ := lambdaS (f₁ + f₂)) (ψ := lambdaS f₁ + lambdaS f₂)
    (lambdaS_add_equiv_ket f₁ f₂) x), LinearMap.add_apply, map_add]

/-- Vacuum vector `Ω` in `Row5Hilbert`. -/
def row5Vac : Row5Hilbert := vecH (ket (.base 1))

lemma norm_row5Vac_sq : ‖row5Vac‖ ^ 2 = 1 := by
  rw [row5Vac, norm_vecH_sq, pairV_apply, bip_ket]
  simp only [ipAltMon, mul_one, quartetTau_one]

def piAPre (a : A) : Row5PreH →L[ℝ] Row5PreH :=
  (nullV.mapQ nullV (lambdaA a) (fun _ hx => lambdaA_mem_nullV a hx)).mkContinuous ‖a‖ fun x => by
    obtain ⟨u, rfl⟩ := toPreH_surjective x
    change ‖toPreH (lambdaA a u)‖ ≤ ‖a‖ * ‖toPreH u‖
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg a) (norm_nonneg _)), mul_pow,
      norm_toPreH_sq, norm_toPreH_sq]
    exact pairV_lambdaA_le a u

def piAOp (a : A) : Row5Hilbert →L[ℝ] Row5Hilbert := (piAPre a).completion

lemma piAOp_vecH (a : A) (x : AltVec) : piAOp a (vecH x) = vecH (lambdaA a x) :=
  (piAPre a).completion_apply_coe (toPreH x)

lemma norm_piAOp_le (a : A) : ‖piAOp a‖ ≤ ‖a‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun z => ?_
  refine dense_vecH.induction_on z (isClosed_le (by fun_prop) (by fun_prop)) fun x => ?_
  rw [piAOp_vecH]
  have hsq : ‖vecH (lambdaA a x)‖ ^ 2 ≤ (‖a‖ * ‖vecH x‖) ^ 2 := by
    rw [mul_pow, norm_vecH_sq, norm_vecH_sq]
    exact pairV_lambdaA_le a x
  exact le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg a) (norm_nonneg _))

lemma piAOp_adjoint (a : A) : (piAOp a).adjoint = piAOp (symAdj a) := by
  refine ContinuousLinearMap.ext fun x => ext_inner_left ℝ fun y => ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  refine dense_vecH.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) fun u => ?_
  refine dense_vecH.induction_on y (isClosed_eq (by fun_prop) (by fun_prop)) fun v => ?_
  rw [piAOp_vecH, piAOp_vecH, inner_vecH, inner_vecH, pairV_apply, pairV_apply, bip_lambdaA_adjoint]

/-- Left representation `piA : quartetSymModel.dom →ₐ[ℝ] (Row5Hilbert →L[ℝ] Row5Hilbert)`. -/
def piA : A →ₐ[ℝ] (Row5Hilbert →L[ℝ] Row5Hilbert) where
  toFun := piAOp
  map_one' := ext_vecH fun x => by
    rw [piAOp_vecH, one_apply_eq_self, vecH_lambdaA_one]
  map_mul' a₁ a₂ := ext_vecH fun x => by
    rw [mul_apply_eq_comp, piAOp_vecH, piAOp_vecH, piAOp_vecH, vecH_lambdaA_mul]
  map_zero' := ext_vecH fun x => by
    have h0 : (0 : A) = (0 : ℝ) • (1 : A) := (zero_smul ℝ (1 : A)).symm
    rw [h0, piAOp_vecH, _root_.zero_apply, vecH_lambdaA_smul, zero_smul]
  map_add' a₁ a₂ := ext_vecH fun x => by
    rw [_root_.add_apply, piAOp_vecH, piAOp_vecH, piAOp_vecH, vecH_lambdaA_add]
  commutes' r := ext_vecH fun x => by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, _root_.smul_apply,
      one_apply_eq_self, piAOp_vecH, vecH_lambdaA_smul, vecH_lambdaA_one]

def piSPre (f : MelAlg) : Row5PreH →L[ℝ] Row5PreH :=
  (nullV.mapQ nullV (lambdaS f) (fun _ hx => lambdaS_mem_nullV f hx)).mkContinuous ‖f‖ fun x => by
    obtain ⟨u, rfl⟩ := toPreH_surjective x
    change ‖toPreH (lambdaS f u)‖ ≤ ‖f‖ * ‖toPreH u‖
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg f) (norm_nonneg _)), mul_pow,
      norm_toPreH_sq, norm_toPreH_sq]
    exact pairV_lambdaS_le f u

def piSOp (f : MelAlg) : Row5Hilbert →L[ℝ] Row5Hilbert := (piSPre f).completion

lemma piSOp_vecH (f : MelAlg) (x : AltVec) : piSOp f (vecH x) = vecH (lambdaS f x) :=
  (piSPre f).completion_apply_coe (toPreH x)

lemma norm_piSOp_le (f : MelAlg) : ‖piSOp f‖ ≤ ‖f‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun z => ?_
  refine dense_vecH.induction_on z (isClosed_le (by fun_prop) (by fun_prop)) fun x => ?_
  rw [piSOp_vecH]
  have hsq : ‖vecH (lambdaS f x)‖ ^ 2 ≤ (‖f‖ * ‖vecH x‖) ^ 2 := by
    rw [mul_pow, norm_vecH_sq, norm_vecH_sq]
    exact pairV_lambdaS_le f x
  exact le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg f) (norm_nonneg _))

lemma piSOp_adjoint (f : MelAlg) : (piSOp f).adjoint = piSOp f := by
  refine ContinuousLinearMap.ext fun x => ext_inner_left ℝ fun y => ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  refine dense_vecH.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) fun u => ?_
  refine dense_vecH.induction_on y (isClosed_eq (by fun_prop) (by fun_prop)) fun v => ?_
  rw [piSOp_vecH, piSOp_vecH, inner_vecH, inner_vecH, pairV_apply, pairV_apply, bip_lambdaS_adjoint]

set_option synthInstance.maxHeartbeats 100000 in -- instance search on the subalgebra `A`
lemma piA_add (a b : A) : piA (a + b) = piA a + piA b := map_add piA a b

set_option synthInstance.maxHeartbeats 100000 in -- instance search on the subalgebra `A`
lemma piA_smul (r : ℝ) (a : A) : piA (r • a) = r • piA a := map_smul piA r a

/-- Left representation `piS : MelAlg →ₐ[ℝ] (Row5Hilbert →L[ℝ] Row5Hilbert)`. -/
def piS : MelAlg →ₐ[ℝ] (Row5Hilbert →L[ℝ] Row5Hilbert) where
  toFun := piSOp
  map_one' := ext_vecH fun x => by
    rw [piSOp_vecH, one_apply_eq_self, vecH_lambdaS_one]
  map_mul' f₁ f₂ := ext_vecH fun x => by
    rw [mul_apply_eq_comp, piSOp_vecH, piSOp_vecH, piSOp_vecH, vecH_lambdaS_mul]
  map_zero' := ext_vecH fun x => by
    have h0 : (0 : MelAlg) = (0 : ℝ) • (1 : MelAlg) := (zero_smul ℝ (1 : MelAlg)).symm
    rw [h0, piSOp_vecH, _root_.zero_apply, vecH_lambdaS_smul, zero_smul]
  map_add' f₁ f₂ := ext_vecH fun x => by
    rw [_root_.add_apply, piSOp_vecH, piSOp_vecH, piSOp_vecH, vecH_lambdaS_add]
  commutes' r := ext_vecH fun x => by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, _root_.smul_apply,
      one_apply_eq_self, piSOp_vecH, vecH_lambdaS_smul, vecH_lambdaS_one]

lemma piA_baseEmbed_eq_piS (b : B) : piA (ιA b) = piS (melBaseEmbed b) :=
  ext_vecH fun x => by
    change piAOp (ιA b) (vecH x) = piSOp (melBaseEmbed b) (vecH x)
    rw [piAOp_vecH, piSOp_vecH]
    exact vecH_eq_of_equivV (equivV_of_ket (φ := lambdaA (ιA b)) (ψ := lambdaS (melBaseEmbed b))
      (lambdaA_iota_equiv_lambdaS_iota b) x)

lemma piA_vac_inner (a : A) :
    ⟪row5Vac, piA a row5Vac⟫ = quartetTau (quartetSymModel.E a) := by
  change ⟪vecH (ket (.base 1)), piAOp a (vecH (ket (.base 1)))⟫ = _
  rw [piAOp_vecH, inner_vecH, pairV_apply, lambdaA_ket]
  simp [lambdaAMon_base, ipAltMon]

lemma piS_vac_inner (f : MelAlg) :
    ⟪row5Vac, piS f row5Vac⟫ = quartetTau (melExpect f) := by
  change ⟪vecH (ket (.base 1)), piSOp f (vecH (ket (.base 1)))⟫ = _
  rw [piSOp_vecH, inner_vecH, pairV_apply, lambdaS_ket]
  simp [lambdaSMon_base, ipAltMon]

/-- `piS` is an exact norm isometry from `MelAlg` into `B(Row5Hilbert)`. -/
theorem norm_piS_eq (f : MelAlg) : ‖piS f‖ = ‖f‖ := by
  refine le_antisymm (norm_piSOp_le f) ?_
  let C : ℝ := ‖piS f‖
  by_contra! hlt
  have hnot : ¬ ∀ p : MellinDom, ‖f p‖ ≤ C := by
    intro hall
    exact hlt.not_ge ((ContinuousMap.norm_le f (norm_nonneg (piS f))).mpr hall)
  push Not at hnot
  obtain ⟨p₀, hp₀⟩ := hnot
  rw [Real.norm_eq_abs] at hp₀
  have hsq_pos : 0 < f p₀ ^ 2 - C ^ 2 := by
    have h1 : C ^ 2 < |f p₀| ^ 2 := pow_lt_pow_left₀ hp₀ (norm_nonneg (piS f)) (by decide)
    rw [sq_abs] at h1
    linarith
  let g : MelAlg := ⟨fun p => max (f p ^ 2 - C ^ 2) 0, by fun_prop⟩
  have hg_nn : ∀ p, 0 ≤ g p := fun p => le_max_right _ _
  have hg_pos : 0 < g p₀ := lt_of_lt_of_le hsq_pos (le_max_left _ _)
  have hg_mul : g * g * (f * f - (C ^ 2) • (1 : MelAlg)) = g * g * g := by
    ext p
    change g p * g p * (f p * f p - C ^ 2 * 1) = g p * g p * g p
    rw [mul_one, ← sq]
    change max (f p ^ 2 - C ^ 2) 0 ^ 2 * (f p * f p - C ^ 2) =
      max (f p ^ 2 - C ^ 2) 0 ^ 2 * max (f p ^ 2 - C ^ 2) 0
    rcases le_total (f p ^ 2 - C ^ 2) 0 with h | h
    · rw [max_eq_right h]; ring
    · rw [max_eq_left h]; ring
  let x : Row5Hilbert := piS g row5Vac
  have hnorm_le : ‖piS f x‖ ^ 2 ≤ C ^ 2 * ‖x‖ ^ 2 := by
    have h1 := (piS f).le_opNorm x
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rwa [mul_pow] at h2
  have hdiff : ‖piS f x‖ ^ 2 - C ^ 2 * ‖x‖ ^ 2 = quartetTau (melExpect (g * g * g)) := by
    have h1 : ‖piS f x‖ ^ 2 = ⟪row5Vac, piS (g * g * (f * f)) row5Vac⟫ := by
      rw [← real_inner_self_eq_norm_sq, show x = piS g row5Vac from rfl]
      change ⟪piSOp f (piSOp g row5Vac), piSOp f (piSOp g row5Vac)⟫ = _
      rw [← ContinuousLinearMap.adjoint_inner_right, piSOp_adjoint,
        ← ContinuousLinearMap.adjoint_inner_right, piSOp_adjoint]
      change ⟪row5Vac, (piS g * piS f * piS f * piS g) row5Vac⟫ = _
      rw [← map_mul, ← map_mul, ← map_mul]
      congr 2; ring_nf
    have h2 : ‖x‖ ^ 2 = ⟪row5Vac, piS (g * g) row5Vac⟫ := by
      rw [← real_inner_self_eq_norm_sq, show x = piS g row5Vac from rfl]
      change ⟪piSOp g row5Vac, piSOp g row5Vac⟫ = _
      rw [← ContinuousLinearMap.adjoint_inner_right, piSOp_adjoint]
      change ⟪row5Vac, (piS g * piS g) row5Vac⟫ = _
      rw [← map_mul]
    rw [h1, h2, ← real_inner_smul_right, ← inner_sub_right]
    have h3 : piS (g * g * (f * f)) row5Vac - C ^ 2 • piS (g * g) row5Vac =
        piS (g * g * (f * f - (C ^ 2) • (1 : MelAlg))) row5Vac := by
      rw [mul_sub, map_sub, mul_smul_comm, mul_one, map_smul, _root_.sub_apply, _root_.smul_apply]
    rw [h3, hg_mul, piS_vac_inner]
  have hstrict : 0 < quartetTau (melExpect (g * g * g)) :=
    quartetTau_pos_of_nonneg_of_pos _ (melExpect_nonneg fun p => mul_nonneg (mul_nonneg (hg_nn p)
      (hg_nn p)) (hg_nn p)) (melExpect_strict (fun p => mul_nonneg (mul_nonneg (hg_nn p)
      (hg_nn p)) (hg_nn p)) (mul_pos (mul_pos hg_pos hg_pos) hg_pos))
  linarith

/-- Closed operator algebra generated by `piA(quartetSymModel.dom)` and `piS(MelAlg)` inside
`Row5Hilbert →L[ℝ] Row5Hilbert`. -/
def row5AmalgAlg : Subalgebra ℝ (Row5Hilbert →L[ℝ] Row5Hilbert) :=
  (Algebra.adjoin ℝ (Set.range piA ∪ Set.range piS)).topologicalClosure

/-- Concrete real Banach algebra carrier of the Row 5 amalgamated free product model. -/
theorem row5AmalgAlg_closed :
    IsClosed (row5AmalgAlg : Set (Row5Hilbert →L[ℝ] Row5Hilbert)) :=
  Subalgebra.isClosed_topologicalClosure _

/-- Concrete real Banach algebra carrier of the Row 5 amalgamated free product model: the closed
subalgebra `row5AmalgAlg`, as a type synonym carrying only its normed algebra and completeness
structures, so that it matches the instance arguments of the abstract Row 5 reductions. -/
def Row5AmalgAlg : Type := row5AmalgAlg

instance : NormedRing Row5AmalgAlg := inferInstanceAs (NormedRing row5AmalgAlg)

instance : NormedAlgebra ℝ Row5AmalgAlg := inferInstanceAs (NormedAlgebra ℝ row5AmalgAlg)

instance : CompleteSpace Row5AmalgAlg :=
  haveI : CompleteSpace row5AmalgAlg := row5AmalgAlg_closed.completeSpace_coe
  inferInstanceAs (CompleteSpace row5AmalgAlg)

/-- Canonical embedding `L : quartetSymModel.dom →ₐ[ℝ] Row5AmalgAlg`. -/
def row5AmalgL : A →ₐ[ℝ] Row5AmalgAlg where
  toFun a := ⟨piA a, subset_closure (Algebra.subset_adjoin (Or.inl (Set.mem_range_self a)))⟩
  map_one' := Subtype.ext (map_one piA)
  map_mul' a b := Subtype.ext (map_mul piA a b)
  map_zero' := Subtype.ext (map_zero piA)
  map_add' a b := Subtype.ext (map_add piA a b)
  commutes' r := Subtype.ext (piA.commutes r)

theorem norm_row5AmalgL_le (a : A) : ‖row5AmalgL a‖ ≤ ‖a‖ := norm_piAOp_le a

theorem continuous_row5AmalgL : Continuous row5AmalgL :=
  (row5AmalgL.toLinearMap.mkContinuous 1 fun a =>
    (norm_row5AmalgL_le a).trans_eq (one_mul _).symm).continuous

/-- Canonical embedding `MelAlg →ₐ[ℝ] Row5AmalgAlg`. -/
def row5AmalgSMap : MelAlg →ₐ[ℝ] Row5AmalgAlg where
  toFun f := ⟨piS f, subset_closure (Algebra.subset_adjoin (Or.inr (Set.mem_range_self f)))⟩
  map_one' := Subtype.ext (map_one piS)
  map_mul' f g := Subtype.ext (map_mul piS f g)
  map_zero' := Subtype.ext (map_zero piS)
  map_add' f g := Subtype.ext (map_add piS f g)
  commutes' r := Subtype.ext (piS.commutes r)

theorem norm_row5AmalgSMap (f : MelAlg) : ‖row5AmalgSMap f‖ = ‖f‖ := norm_piS_eq f

theorem row5AmalgL_baseEmbed_eq_SMap (b : B) :
    row5AmalgL (baseEmbed quartetSymModel b) = row5AmalgSMap (melBaseEmbed b) :=
  Subtype.ext (piA_baseEmbed_eq_piS b)

/-- Closed Mellin subalgebra `Sfree = range row5AmalgSMap` inside `Row5AmalgAlg`. -/
def row5AmalgSfree : Subalgebra ℝ Row5AmalgAlg := row5AmalgSMap.range

theorem row5AmalgSfree_closed : IsClosed (row5AmalgSfree : Set Row5AmalgAlg) := by
  let iso : MelAlg →ₗᵢ[ℝ] Row5AmalgAlg :=
    { toLinearMap := row5AmalgSMap.toLinearMap
      norm_map' := norm_row5AmalgSMap }
  exact iso.isometry.antilipschitzWith.isClosed_range iso.isometry.uniformContinuous

/-- Commuting standard semicircular generators `h₀, h₁`, basis element `Φ_{1,0}`, and scaled
Mellin variable `Y = β₆ (h₀ + h₁) / 2` inside `Row5AmalgAlg`. -/
def row5AmalgH0 : Row5AmalgAlg := row5AmalgSMap melH0

def row5AmalgH1 : Row5AmalgAlg := row5AmalgSMap melH1

def row5AmalgPhi10 : Row5AmalgAlg := row5AmalgSMap melPhi10

def row5AmalgY : Row5AmalgAlg := row5AmalgSMap melY

theorem row5AmalgY_mem_Sfree : row5AmalgY ∈ row5AmalgSfree := ⟨melY, rfl⟩

theorem row5AmalgH0_mem_Sfree : row5AmalgH0 ∈ row5AmalgSfree := ⟨melH0, rfl⟩

theorem row5AmalgH1_mem_Sfree : row5AmalgH1 ∈ row5AmalgSfree := ⟨melH1, rfl⟩

theorem row5AmalgPhi10_mem_Sfree : row5AmalgPhi10 ∈ row5AmalgSfree := ⟨melPhi10, rfl⟩

theorem row5AmalgL_baseEmbed_mem_Sfree (b : B) :
    row5AmalgL (baseEmbed quartetSymModel b) ∈ row5AmalgSfree :=
  ⟨melBaseEmbed b, (row5AmalgL_baseEmbed_eq_SMap b).symm⟩

theorem row5ScaleY_smul_row5AmalgPhi10 :
    row5ScaleY (Quartet.qParamB : ℝ) • row5AmalgPhi10 = row5AmalgY := by
  rw [row5AmalgPhi10, row5AmalgY, ← map_smul, row5ScaleY_smul_melPhi10]

/-- Deterministic cyclic subspace `H_A = closure {piA a Ω | a ∈ A}` inside `Row5Hilbert`. -/
def detSubspace : Submodule ℝ Row5Hilbert :=
  (LinearMap.range ((ContinuousLinearMap.apply ℝ Row5Hilbert row5Vac).toLinearMap.comp
    piA.toLinearMap)).topologicalClosure

lemma detSubspace_closed : IsClosed (detSubspace : Set Row5Hilbert) :=
  Submodule.isClosed_topologicalClosure _

instance : CompleteSpace detSubspace := detSubspace_closed.completeSpace_coe

instance : detSubspace.HasOrthogonalProjection :=
  Submodule.HasOrthogonalProjection.ofCompleteSpace detSubspace

/-- Orthogonal projection `P_A` onto `detSubspace`. -/
def detProj : Row5Hilbert →L[ℝ] Row5Hilbert := detSubspace.starProjection

lemma piA_vac_mem_detSubspace (a : A) : piA a row5Vac ∈ detSubspace :=
  Submodule.le_topologicalClosure _ ⟨a, rfl⟩

lemma row5Vac_mem_detSubspace : row5Vac ∈ detSubspace := by
  have h := piA_vac_mem_detSubspace 1
  rwa [map_one, one_apply_eq_self] at h

lemma detProj_vac : detProj row5Vac = row5Vac :=
  detSubspace.starProjection_eq_self_iff.mpr row5Vac_mem_detSubspace

lemma detProj_eq_self {v : Row5Hilbert} (hv : v ∈ detSubspace) : detProj v = v :=
  detSubspace.starProjection_eq_self_iff.mpr hv

lemma detProj_symm : SymOp detProj := fun x y => by
  have h1 := detSubspace.starProjection_inner_eq_zero y (detProj x)
    (detSubspace.starProjection_apply_mem x)
  have h2 := detSubspace.starProjection_inner_eq_zero x (detProj y)
    (detSubspace.starProjection_apply_mem y)
  rw [inner_sub_left, sub_eq_zero] at h1 h2
  calc ⟪detProj x, y⟫ = ⟪y, detProj x⟫ := real_inner_comm _ _
    _ = ⟪detProj y, detProj x⟫ := h1
    _ = ⟪detProj x, detProj y⟫ := real_inner_comm _ _
    _ = ⟪x, detProj y⟫ := h2.symm

lemma detProj_adjoint : detProj.adjoint = detProj :=
  (symOp_iff_adjoint_eq detProj).mp detProj_symm

lemma detProj_mul_self : detProj * detProj = detProj :=
  detSubspace.isIdempotentElem_starProjection

lemma detProj_norm_le : ‖detProj‖ ≤ 1 := detSubspace.starProjection_norm_le

lemma piA_maps_detSubspace (a : A) {v : Row5Hilbert} (hv : v ∈ detSubspace) :
    piA a v ∈ detSubspace := by
  have hcl : IsClosed {u : Row5Hilbert | piA a u ∈ detSubspace} :=
    detSubspace_closed.preimage (piA a).continuous
  refine closure_minimal ?_ hcl hv
  rintro _ ⟨b, rfl⟩
  change piA a (piA b row5Vac) ∈ detSubspace
  rw [← mul_apply_eq_comp, ← map_mul]
  exact piA_vac_mem_detSubspace (a * b)

lemma piA_comm_detProj (a : A) : piA a * detProj = detProj * piA a := by
  refine ContinuousLinearMap.ext fun x => ?_
  change piA a (detProj x) = detProj (piA a x)
  symm
  refine detSubspace.eq_starProjection_of_mem_of_inner_eq_zero
    (piA_maps_detSubspace a (detSubspace.starProjection_apply_mem x)) fun w hw => ?_
  rw [← map_sub]
  change ⟪piAOp a (x - detProj x), w⟫ = 0
  rw [← ContinuousLinearMap.adjoint_inner_right, piAOp_adjoint]
  exact detSubspace.starProjection_inner_eq_zero x _ (piA_maps_detSubspace (symAdj a) hw)

/-- Exact isometry of the compressed deterministic representation `a ↦ piA a * detProj`. -/
theorem norm_piA_mul_detProj (a : A) : ‖piA a * detProj‖ = ‖a‖ := by
  refine le_antisymm ?_ ?_
  · calc ‖piA a * detProj‖ ≤ ‖piA a‖ * ‖detProj‖ := norm_mul_le _ _
      _ ≤ ‖a‖ * 1 := mul_le_mul (norm_piAOp_le a) detProj_norm_le (norm_nonneg _) (norm_nonneg _)
      _ = ‖a‖ := mul_one _
  · let M : ℝ := ‖piA a * detProj‖
    refine norm_le_of_symTrace_pow_bound a (norm_nonneg _) fun k => ?_
    let T : A := symAdj a * a
    have hT_op : piA T * detProj = (piA a * detProj).adjoint * (piA a * detProj) := by
      have hadj : (piA a * detProj).adjoint = piA (symAdj a) * detProj := by
        rw [show (piA a * detProj).adjoint = detProj.adjoint * (piA a).adjoint from
            ContinuousLinearMap.adjoint_comp _ _, detProj_adjoint,
          show (piA a).adjoint = piA (symAdj a) from piAOp_adjoint a, piA_comm_detProj]
      rw [hadj, mul_assoc, ← mul_assoc detProj (piA a), ← piA_comm_detProj, mul_assoc (piA a),
        detProj_mul_self, ← mul_assoc, ← map_mul]
    have hT_norm : ‖piA T * detProj‖ ≤ M ^ 2 := by
      rw [hT_op, sq]
      calc ‖(piA a * detProj).adjoint * (piA a * detProj)‖
          ≤ ‖(piA a * detProj).adjoint‖ * ‖piA a * detProj‖ := norm_mul_le _ _
        _ = M * M := by rw [ContinuousLinearMap.adjoint.norm_map]
    have hpow_op : ∀ n : ℕ, ((piA T * detProj) ^ n) row5Vac = piA (T ^ n) row5Vac := fun n => by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', mul_apply_eq_comp, ih, mul_apply_eq_comp,
          detProj_eq_self (piA_vac_mem_detSubspace _), pow_succ', map_mul piA T (T ^ n),
          mul_apply_eq_comp]
    have hnorm_k : ‖piA (T ^ k) row5Vac‖ ≤ (M ^ 2) ^ k := by
      rw [← hpow_op k]
      have hvac : ‖row5Vac‖ = 1 := by nlinarith [norm_row5Vac_sq, norm_nonneg row5Vac]
      have hstep : ∀ n : ℕ, ‖((piA T * detProj) ^ n) row5Vac‖ ≤ (M ^ 2) ^ n * ‖row5Vac‖ := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_assoc]
          exact ((piA T * detProj).le_opNorm _).trans
            (mul_le_mul hT_norm ih (norm_nonneg _) (sq_nonneg M))
      simpa only [hvac, mul_one] using hstep k
    have htr : quartetTau (quartetSymModel.E (T ^ (2 * k))) = ‖piA (T ^ k) row5Vac‖ ^ 2 := by
      rw [← piA_vac_inner, ← real_inner_self_eq_norm_sq]
      change ⟪row5Vac, piAOp (T ^ (2 * k)) row5Vac⟫ = ⟪piAOp (T ^ k) row5Vac, piAOp (T ^ k) row5Vac⟫
      rw [← ContinuousLinearMap.adjoint_inner_right, piAOp_adjoint]
      have hTsym : ∀ n : ℕ, symAdj (T ^ n) = T ^ n := fun n => by
        induction n with
        | zero => simp
        | succ m ih =>
          have hT1 : symAdj T = T := by simp [T]
          rw [pow_succ, symAdj_mul, ih, hT1, ← pow_succ', pow_succ]
      rw [hTsym k, ← mul_apply_eq_comp]
      change ⟪row5Vac, piA (T ^ (2 * k)) row5Vac⟫ = ⟪row5Vac, (piA (T ^ k) * piA (T ^ k)) row5Vac⟫
      rw [← map_mul, ← pow_add, ← two_mul]
    rw [htr, mul_comm 2 k, pow_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) hnorm_k 2

lemma vecH_consS_mem_detSubspace_orth (f : MelCenter) (t : TailA) :
    vecH (ket (.consS f t)) ∈ detSubspaceᗮ := by
  intro v hv
  have hcl : IsClosed {u : Row5Hilbert | ⟪u, vecH (ket (.consS f t))⟫ = 0} :=
    isClosed_eq (by fun_prop) continuous_const
  refine closure_minimal ?_ hcl hv
  rintro _ ⟨a, rfl⟩
  change ⟪piAOp a (vecH (ket (.base 1))), vecH (ket (.consS f t))⟫ = 0
  rw [piAOp_vecH, inner_vecH, pairV_apply, lambdaA_ket]
  simp [lambdaAMon_base, ipAltMon]

/-- Closed subspace of `Row5Hilbert` spanned by `vecH (ket (.consS f t))`. -/
def melHeadSubspace : Submodule ℝ Row5Hilbert :=
  (Submodule.span ℝ {v : Row5Hilbert | ∃ (f : MelCenter) (t : TailA),
    v = vecH (ket (.consS f t))}).topologicalClosure

/-- Closed subspace of `Row5Hilbert` spanned by `vecH (ket (.consA a (.consS f t)))`. -/
def detMelSubspace : Submodule ℝ Row5Hilbert :=
  (Submodule.span ℝ {v : Row5Hilbert | ∃ (a : DetCenter) (f : MelCenter) (t : TailA),
    v = vecH (ket (.consA a (.consS f t)))}).topologicalClosure

lemma melHeadSubspace_closed : IsClosed (melHeadSubspace : Set Row5Hilbert) :=
  Submodule.isClosed_topologicalClosure _

lemma detMelSubspace_closed : IsClosed (detMelSubspace : Set Row5Hilbert) :=
  Submodule.isClosed_topologicalClosure _

lemma melHeadSubspace_le_detOrth : melHeadSubspace ≤ detSubspaceᗮ := by
  refine closure_minimal ?_ detSubspace.isClosed_orthogonal
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨f, t, rfl⟩
  exact vecH_consS_mem_detSubspace_orth f t

lemma piS_center_maps_det_to_melHead (f : MelCenter) {v : Row5Hilbert}
    (hv : v ∈ detSubspace) : piS f.val v ∈ melHeadSubspace := by
  have hcl : IsClosed {u : Row5Hilbert | piS f.val u ∈ melHeadSubspace} :=
    melHeadSubspace_closed.preimage (piS f.val).continuous
  refine closure_minimal ?_ hcl hv
  rintro _ ⟨a, rfl⟩
  change piSOp f.val (piAOp a (vecH (ket (.base 1)))) ∈ melHeadSubspace
  rw [piAOp_vecH, piSOp_vecH, lambdaA_ket, lambdaAMon_base, map_add, lambdaS_ket, lambdaS_ket,
    lambdaSMon_base, lambdaSMon_consA, f.property, centerS_eq_self]
  have h0b : EquivV (ket (.base (0 * (quartetSymModel.E a * 1)))) 0 := by
    rw [zero_mul]; exact equivV_base_zero
  have h0a : EquivV (ket (.consA (mulLeftBA 0 (mulRightBA (centerA a) 1)) (.base 1))) 0 := by
    have h0 : mulLeftBA 0 (mulRightBA (centerA a) 1) = ⟨0, ContinuousLinearMap.map_zero _⟩ := by
      apply Subtype.ext; simp [mulLeftBA, ιA_zero]
    rw [h0]; exact equivV_consA_zero _
  rw [map_add, map_add, map_add, vecH_eq_of_equivV h0b, vecH_eq_of_equivV h0a, map_zero, zero_add,
    zero_add]
  refine melHeadSubspace.add_mem ?_ ?_
  · exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨_, _, rfl⟩)
  · exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨_, _, rfl⟩)

lemma piA_center_maps_melHead_to_detMel (a : DetCenter) {v : Row5Hilbert}
    (hv : v ∈ melHeadSubspace) : piA a.val v ∈ detMelSubspace := by
  let K : Submodule ℝ Row5Hilbert := detMelSubspace.comap (piA a.val).toLinearMap
  have hcl : IsClosed (K : Set Row5Hilbert) :=
    detMelSubspace_closed.preimage (piA a.val).continuous
  refine closure_minimal ?_ hcl hv
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨f, t, rfl⟩
  change piAOp a.val (vecH (ket (.consS f t))) ∈ detMelSubspace
  rw [piAOp_vecH, lambdaA_ket, lambdaAMon_consS, a.property, centerA_eq_self, map_add]
  have h0 : mulBS 0 f = ⟨0, ContinuousLinearMap.map_zero _⟩ := by apply Subtype.ext; simp [mulBS]
  rw [h0, vecH_eq_of_equivV (equivV_consS_zero t), map_zero, zero_add]
  exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨a, f, t, rfl⟩)

lemma piS_center_maps_detMel_to_melHead (f : MelCenter) {v : Row5Hilbert}
    (hv : v ∈ detMelSubspace) : piS f.val v ∈ melHeadSubspace := by
  let K : Submodule ℝ Row5Hilbert := melHeadSubspace.comap (piS f.val).toLinearMap
  have hcl : IsClosed (K : Set Row5Hilbert) :=
    melHeadSubspace_closed.preimage (piS f.val).continuous
  refine closure_minimal ?_ hcl hv
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨a, g, t, rfl⟩
  change piSOp f.val (vecH (ket (.consA a (.consS g t)))) ∈ melHeadSubspace
  rw [piSOp_vecH, lambdaS_ket, lambdaSMon_consA, f.property, centerS_eq_self, map_add]
  have h0 : mulLeftBA 0 a = ⟨0,
  ContinuousLinearMap.map_zero _⟩ := by apply Subtype.ext; simp [mulLeftBA, ιA_zero]
  rw [h0, vecH_eq_of_equivV (equivV_consA_zero (.consS g t)), map_zero, zero_add]
  exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨f, .consA a (.consS g t), rfl⟩)

/-- Pure alternating centered words beginning and ending in `piS(MelCenter)`. -/
inductive PureReduced : (Row5Hilbert →L[ℝ] Row5Hilbert) → Prop
  | single (f : MelCenter) : PureReduced (piS f.val)
  | step (f : MelCenter) (a : DetCenter) {z} (hz : PureReduced z) :
      PureReduced (piS f.val * piA a.val * z)

lemma pureReduced_maps_det_to_melHead {z : Row5Hilbert →L[ℝ] Row5Hilbert}
    (hz : PureReduced z) : ∀ v ∈ detSubspace, z v ∈ melHeadSubspace := by
  induction hz with
  | single f => exact fun v hv => piS_center_maps_det_to_melHead f hv
  | step f a _ ih =>
    intro v hv
    rw [mul_assoc, mul_apply_eq_comp, mul_apply_eq_comp]
    exact piS_center_maps_detMel_to_melHead f
      (piA_center_maps_melHead_to_detMel a (ih v hv))

lemma detProj_mul_pureReduced_mul_detProj {z : Row5Hilbert →L[ℝ] Row5Hilbert}
    (hz : PureReduced z) : detProj * z * detProj = 0 := by
  refine ContinuousLinearMap.ext fun x => ?_
  change detProj (z (detProj x)) = 0
  have hmem : z (detProj x) ∈ detSubspaceᗮ :=
    melHeadSubspace_le_detOrth
      (pureReduced_maps_det_to_melHead hz _ (detSubspace.starProjection_apply_mem x))
  have hker := detSubspace.ker_starProjection
  have : z (detProj x) ∈ detProj.ker := by rwa [detProj, hker]
  exact this

/-- Linear span of `piA a` and sandwiched `PureReduced` words inside `B(Row5Hilbert)`. -/
def reducedSpan : Submodule ℝ (Row5Hilbert →L[ℝ] Row5Hilbert) :=
  Submodule.span ℝ
    ({T | ∃ a : A, T = piA a} ∪
      {T | ∃ (aL aR : A) (z : Row5Hilbert →L[ℝ] Row5Hilbert),
        PureReduced z ∧ T = piA aL * z * piA aR})

lemma piA_mem_reducedSpan (a : A) : piA a ∈ reducedSpan :=
  Submodule.subset_span (Or.inl ⟨a, rfl⟩)

lemma sandwich_mem_reducedSpan (aL aR : A) {z : Row5Hilbert →L[ℝ] Row5Hilbert}
    (hz : PureReduced z) : piA aL * z * piA aR ∈ reducedSpan :=
  Submodule.subset_span (Or.inr ⟨aL, aR, z, hz, rfl⟩)

lemma piA_mul_mem_reducedSpan (a : A) {T : Row5Hilbert →L[ℝ] Row5Hilbert}
    (hT : T ∈ reducedSpan) : piA a * T ∈ reducedSpan := by
  induction hT using Submodule.span_induction with
  | mem U hU =>
    rcases hU with ⟨b, rfl⟩ | ⟨aL, aR, z, hz, rfl⟩
    · rw [← map_mul]; exact piA_mem_reducedSpan (a * b)
    · rw [← mul_assoc, ← mul_assoc, ← map_mul]
      exact sandwich_mem_reducedSpan (a * aL) aR hz
  | zero => rw [mul_zero]; exact reducedSpan.zero_mem
  | add U V _ _ ihU ihV => rw [mul_add]; exact reducedSpan.add_mem ihU ihV
  | smul r U _ ihU => rw [mul_smul_comm]; exact reducedSpan.smul_mem r ihU

lemma piS_center_mul_pureReduced_mem (f : MelCenter) (aR : A)
    {z : Row5Hilbert →L[ℝ] Row5Hilbert} (hz : PureReduced z) :
    piS f.val * z * piA aR ∈ reducedSpan := by
  cases hz with
  | single g =>
    have hsplit : f.val * g.val = melBaseEmbed (melExpect (f.val * g.val)) +
        (centerS (f.val * g.val)).val := by
      rw [centerS_val]; abel
    rw [← map_mul, hsplit, map_add, ← piA_baseEmbed_eq_piS, add_mul, ← map_mul]
    refine reducedSpan.add_mem (piA_mem_reducedSpan _) ?_
    have h1 : piS (centerS (f.val * g.val)).val * piA aR =
        piA 1 * piS (centerS (f.val * g.val)).val * piA aR := by rw [map_one, one_mul]
    rw [h1]
    exact sandwich_mem_reducedSpan 1 aR (.single (centerS (f.val * g.val)))
  | @step g a₁ z' hz' =>
    have hsplit : f.val * g.val = melBaseEmbed (melExpect (f.val * g.val)) +
        (centerS (f.val * g.val)).val := by
      rw [centerS_val]; abel
    have hassoc : piS f.val * (piS g.val * piA a₁.val * z') * piA aR =
        (piS (f.val * g.val) * piA a₁.val) * z' * piA aR := by
      rw [map_mul]; simp only [mul_assoc]
    rw [hassoc, hsplit, map_add, ← piA_baseEmbed_eq_piS, add_mul, ← map_mul, add_mul, add_mul]
    refine reducedSpan.add_mem (sandwich_mem_reducedSpan _ aR hz') ?_
    have h1 : piS (centerS (f.val * g.val)).val * piA a₁.val * z' * piA aR =
        piA 1 * (piS (centerS (f.val * g.val)).val * piA a₁.val * z') * piA aR := by
      rw [map_one, one_mul]
    rw [h1]
    exact sandwich_mem_reducedSpan 1 aR (.step (centerS (f.val * g.val)) a₁ hz')

lemma piS_mul_mem_reducedSpan (f : MelAlg) {T : Row5Hilbert →L[ℝ] Row5Hilbert}
    (hT : T ∈ reducedSpan) : piS f * T ∈ reducedSpan := by
  have hf : f = melBaseEmbed (melExpect f) + (centerS f).val := by rw [centerS_val]; abel
  rw [hf, map_add, ← piA_baseEmbed_eq_piS, add_mul]
  refine reducedSpan.add_mem (piA_mul_mem_reducedSpan _ hT) ?_
  induction hT using Submodule.span_induction with
  | mem U hU =>
    rcases hU with ⟨b, rfl⟩ | ⟨aL, aR, z, hz, rfl⟩
    · have h1 : piS (centerS f).val * piA b = piA 1 * piS (centerS f).val * piA b := by
        rw [map_one, one_mul]
      rw [h1]
      exact sandwich_mem_reducedSpan 1 b (.single (centerS f))
    · have haL : aL = ιA (quartetSymModel.E aL) + (centerA aL).val := by rw [centerA_val]; abel
      rw [haL, piA_add, piA_baseEmbed_eq_piS, add_mul, add_mul, mul_add]
      refine reducedSpan.add_mem ?_ ?_
      · have hprod :
            piS (centerS f).val * (piS (melBaseEmbed (quartetSymModel.E aL)) * z * piA aR) =
            piS (mulBS (quartetSymModel.E aL) (centerS f)).val * z * piA aR := by
          rw [show (mulBS (quartetSymModel.E aL) (centerS f)).val =
              (centerS f).val * melBaseEmbed (quartetSymModel.E aL) from mul_comm _ _,
            map_mul piS]
          simp only [mul_assoc]
        rw [hprod]
        exact piS_center_mul_pureReduced_mem (mulBS (quartetSymModel.E aL) (centerS f)) aR hz
      · have h1 : piS (centerS f).val * (piA (centerA aL).val * z * piA aR) =
            piA 1 * (piS (centerS f).val * piA (centerA aL).val * z) * piA aR := by
          rw [map_one, one_mul]; simp only [mul_assoc]
        rw [h1]
        exact sandwich_mem_reducedSpan 1 aR (.step (centerS f) (centerA aL) hz)
  | zero => rw [mul_zero]; exact reducedSpan.zero_mem
  | add U V _ _ ihU ihV => rw [mul_add]; exact reducedSpan.add_mem ihU ihV
  | smul r U _ ihU => rw [mul_smul_comm]; exact reducedSpan.smul_mem r ihU

lemma adjoin_le_reducedSpan :
    (Algebra.adjoin ℝ (Set.range piA ∪ Set.range piS) : Set (Row5Hilbert →L[ℝ] Row5Hilbert)) ⊆
      reducedSpan := by
  intro T hT
  have hmul : ∀ U ∈ Algebra.adjoin ℝ (Set.range piA ∪ Set.range piS),
      ∀ V ∈ reducedSpan, U * V ∈ reducedSpan := by
    intro U hU
    induction hU using Algebra.adjoin_induction with
    | mem U hU =>
      rcases hU with ⟨a, rfl⟩ | ⟨f, rfl⟩
      · exact fun V hV => piA_mul_mem_reducedSpan a hV
      · exact fun V hV => piS_mul_mem_reducedSpan f hV
    | algebraMap r =>
      intro V hV
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      exact reducedSpan.smul_mem r hV
    | add U W _ _ ihU ihW =>
      intro V hV
      rw [add_mul]
      exact reducedSpan.add_mem (ihU V hV) (ihW V hV)
    | mul U W _ _ ihU ihW =>
      intro V hV
      rw [mul_assoc]
      exact ihU _ (ihW V hV)
  have h1 : (1 : Row5Hilbert →L[ℝ] Row5Hilbert) ∈ reducedSpan := by
    rw [← map_one piA]; exact piA_mem_reducedSpan 1
  have hT1 := hmul T hT 1 h1
  rw [mul_one] at hT1
  exact hT1

/-- Isometric linear embedding `a ↦ piA a * detProj` of `A` into `B(Row5Hilbert)`. -/
def detCompressIso : A →ₗᵢ[ℝ] (Row5Hilbert →L[ℝ] Row5Hilbert) where
  toLinearMap :=
    { toFun := fun a => piA a * detProj
      map_add' := fun a b => by rw [piA_add, add_mul]
      map_smul' := fun r a => by rw [piA_smul, smul_mul_assoc]; rfl }
  norm_map' := norm_piA_mul_detProj

lemma exists_unique_compress (x : Row5AmalgAlg) :
    ∃! a : A, detProj * x.val * detProj = piA a * detProj := by
  have hmem : detProj * x.val * detProj ∈ Set.range detCompressIso := by
    let : CompleteSpace A := quartetSymModel.closed.completeSpace_coe
    have hcl_range : IsClosed (Set.range detCompressIso) :=
      detCompressIso.isometry.antilipschitzWith.isClosed_range
        detCompressIso.isometry.uniformContinuous
    have hcl : IsClosed {T : Row5Hilbert →L[ℝ] Row5Hilbert |
        detProj * T * detProj ∈ Set.range detCompressIso} :=
      hcl_range.preimage (by fun_prop)
    refine closure_minimal (fun T hT => ?_) hcl x.property
    have hsp : T ∈ reducedSpan := adjoin_le_reducedSpan hT
    clear hT
    induction hsp using Submodule.span_induction with
    | mem U hU =>
      rcases hU with ⟨a, rfl⟩ | ⟨aL, aR, z, hz, rfl⟩
      · refine ⟨a, ?_⟩
        change piA a * detProj = detProj * piA a * detProj
        rw [← piA_comm_detProj, mul_assoc, detProj_mul_self]
      · refine ⟨0, ?_⟩
        change piA 0 * detProj = detProj * (piA aL * z * piA aR) * detProj
        rw [map_zero, zero_mul]
        have h0 : detProj * (piA aL * z * piA aR) * detProj =
            piA aL * (detProj * z * detProj) * piA aR := by
          have hL : detProj * piA aL = piA aL * detProj := (piA_comm_detProj aL).symm
          have hR : piA aR * detProj = detProj * piA aR := piA_comm_detProj aR
          calc detProj * (piA aL * z * piA aR) * detProj
              = (detProj * piA aL) * z * (piA aR * detProj) := by simp only [mul_assoc]
            _ = (piA aL * detProj) * z * (detProj * piA aR) := by rw [hL, hR]
            _ = piA aL * (detProj * z * detProj) * piA aR := by simp only [mul_assoc]
        rw [h0, detProj_mul_pureReduced_mul_detProj hz, mul_zero, zero_mul]
    | zero =>
      exact ⟨0, by simp [detCompressIso]⟩
    | add U V _ _ ihU ihV =>
      rcases ihU with ⟨aU, haU⟩
      rcases ihV with ⟨aV, haV⟩
      refine ⟨aU + aV, ?_⟩
      change piA (aU + aV) * detProj = detProj * (U + V) * detProj
      rw [piA_add, add_mul]
      change detCompressIso aU + detCompressIso aV = _
      rw [haU, haV, mul_add, add_mul]
    | smul r U _ ihU =>
      rcases ihU with ⟨aU, haU⟩
      refine ⟨r • aU, ?_⟩
      change piA (r • aU) * detProj = detProj * (r • U) * detProj
      rw [piA_smul, smul_mul_assoc]
      change r • detCompressIso aU = _
      rw [haU, mul_smul_comm, smul_mul_assoc]
  rcases hmem with ⟨a, ha⟩
  refine ⟨a, ha.symm, fun b hb => ?_⟩
  exact detCompressIso.injective (hb.symm.trans ha.symm)

/-- The unique `a : A` with `P_A x P_A = piA a P_A`. -/
def compressA (x : Row5AmalgAlg) : A := (exists_unique_compress x).exists.choose

lemma compressA_spec (x : Row5AmalgAlg) :
    detProj * x.val * detProj = piA (compressA x) * detProj :=
  (exists_unique_compress x).exists.choose_spec

lemma compressA_eq {x : Row5AmalgAlg} {a : A}
    (h : detProj * x.val * detProj = piA a * detProj) : compressA x = a :=
  detCompressIso.injective ((compressA_spec x).symm.trans h)

/-- Conditional expectation `C : Row5AmalgAlg →L[ℝ] quartetSymModel.dom` obtained by orthogonal
compression onto `detSubspace`. -/
def row5AmalgC : Row5AmalgAlg →L[ℝ] A :=
  LinearMap.mkContinuous
    { toFun := compressA
      map_add' := fun x y => compressA_eq (by
        change detProj * (x.val + y.val) * detProj = piA (compressA x + compressA y) * detProj
        rw [mul_add, add_mul, piA_add, add_mul, compressA_spec, compressA_spec])
      map_smul' := fun r x => compressA_eq (by
        change detProj * (r • x.val) * detProj = piA (r • compressA x) * detProj
        rw [mul_smul_comm, smul_mul_assoc, piA_smul, smul_mul_assoc, compressA_spec]) }
    1 fun x => by
      rw [one_mul]
      change ‖compressA x‖ ≤ ‖x.val‖
      rw [← norm_piA_mul_detProj, ← compressA_spec]
      calc ‖detProj * x.val * detProj‖
          ≤ ‖detProj * x.val‖ * ‖detProj‖ := norm_mul_le _ _
        _ ≤ (‖detProj‖ * ‖x.val‖) * 1 :=
            mul_le_mul (norm_mul_le _ _) detProj_norm_le (norm_nonneg _) (by positivity)
        _ ≤ (1 * ‖x.val‖) * 1 := by gcongr; exact detProj_norm_le
        _ = ‖x.val‖ := by ring

lemma detProj_mul_val_mul_detProj (x : Row5AmalgAlg) :
    detProj * x.val * detProj = piA (row5AmalgC x) * detProj :=
  compressA_spec x

theorem row5AmalgC_L (a : A) : row5AmalgC (row5AmalgL a) = a := by
  refine detCompressIso.injective ?_
  change piA (row5AmalgC (row5AmalgL a)) * detProj = piA a * detProj
  rw [← detProj_mul_val_mul_detProj]
  change detProj * piA a * detProj = piA a * detProj
  rw [← piA_comm_detProj, mul_assoc, detProj_mul_self]

theorem row5AmalgC_bimod (a : A) (z : Row5AmalgAlg) (b : A) :
    row5AmalgC (row5AmalgL a * z * row5AmalgL b) = a * row5AmalgC z * b := by
  refine detCompressIso.injective ?_
  change piA (row5AmalgC (row5AmalgL a * z * row5AmalgL b)) * detProj =
    piA (a * row5AmalgC z * b) * detProj
  rw [← detProj_mul_val_mul_detProj]
  change detProj * (piA a * z.val * piA b) * detProj = piA (a * row5AmalgC z * b) * detProj
  have h1 : detProj * (piA a * z.val * piA b) * detProj =
      piA a * (detProj * z.val * detProj) * piA b := by
    calc detProj * (piA a * z.val * piA b) * detProj
        = (detProj * piA a) * z.val * (piA b * detProj) := by simp only [mul_assoc]
      _ = (piA a * detProj) * z.val * (detProj * piA b) := by
          rw [← piA_comm_detProj a, piA_comm_detProj b]
      _ = piA a * (detProj * z.val * detProj) * piA b := by simp only [mul_assoc]
  rw [h1, detProj_mul_val_mul_detProj z, map_mul, map_mul]
  calc piA a * (piA (row5AmalgC z) * detProj) * piA b
      = piA a * piA (row5AmalgC z) * (detProj * piA b) := by simp only [mul_assoc]
    _ = piA a * piA (row5AmalgC z) * (piA b * detProj) := by rw [← piA_comm_detProj b]
    _ = piA a * piA (row5AmalgC z) * piA b * detProj := by simp only [mul_assoc]

theorem row5AmalgC_SMap (f : MelAlg) :
    row5AmalgC (row5AmalgSMap f) = baseEmbed quartetSymModel (melExpect f) := by
  have hf : f = melBaseEmbed (melExpect f) + (centerS f).val := by rw [centerS_val]; abel
  have h0 : row5AmalgC (row5AmalgSMap (centerS f).val) = 0 := by
    refine detCompressIso.injective ?_
    change piA (row5AmalgC (row5AmalgSMap (centerS f).val)) * detProj = piA 0 * detProj
    rw [← detProj_mul_val_mul_detProj, map_zero, zero_mul]
    exact detProj_mul_pureReduced_mul_detProj (.single (centerS f))
  conv_lhs => rw [hf, map_add, ← row5AmalgL_baseEmbed_eq_SMap, map_add]
  rw [row5AmalgC_L, h0, add_zero]

theorem row5AmalgC_reducedWord (z : Row5AmalgAlg)
    (hz : ReducedWord row5AmalgL row5AmalgC quartetSymModel.E row5AmalgSfree z) :
    row5AmalgC z = 0 := by
  have hpure : PureReduced z.val := by
    induction hz with
    | @single x hx hc =>
      obtain ⟨f, rfl⟩ := (AlgHom.mem_range row5AmalgSMap).mp hx
      rw [row5AmalgC_SMap, EA_iota] at hc
      exact PureReduced.single ⟨f, hc⟩
    | @step x y w hx hc hy _ ih =>
      obtain ⟨f, rfl⟩ := (AlgHom.mem_range row5AmalgSMap).mp hx
      rw [row5AmalgC_SMap, EA_iota] at hc
      exact PureReduced.step ⟨f, hc⟩ ⟨y, hy⟩ ih
  refine detCompressIso.injective ?_
  change piA (row5AmalgC z) * detProj = piA 0 * detProj
  rw [← detProj_mul_val_mul_detProj, map_zero, zero_mul]
  exact detProj_mul_pureReduced_mul_detProj hpure

theorem row5Amalg_center (g : B)
    (hg : ‖g‖ < Quartet.semicircleCauchy β₆ (2 * β₆ + 1)) :
    quartetSymModel.E (row5AmalgC (centeredResolvent
      (row5AmalgY - row5AmalgL (baseEmbed quartetSymModel (baseRTransform (avgCumulant β₆) g)))
      (row5AmalgL (baseEmbed quartetSymModel g)))) = 0 := by
  obtain ⟨inv, hmul1, hmul2, hexp⟩ := melCenteredResolvent_exists g hg
  let X_f : MelAlg := melY - melBaseEmbed (baseRTransform (avgCumulant β₆) g)
  let G_f : MelAlg := melBaseEmbed g
  have hX :
      row5AmalgY - row5AmalgL (baseEmbed quartetSymModel (baseRTransform (avgCumulant β₆) g)) =
      row5AmalgSMap X_f := by
    rw [row5AmalgY, row5AmalgL_baseEmbed_eq_SMap, ← map_sub]
  have hG : row5AmalgL (baseEmbed quartetSymModel g) = row5AmalgSMap G_f :=
    row5AmalgL_baseEmbed_eq_SMap g
  have h1 : 1 - row5AmalgSMap X_f * row5AmalgSMap G_f = row5AmalgSMap (1 - X_f * G_f) := by
    rw [map_sub row5AmalgSMap 1 (X_f * G_f), map_one, map_mul]
  have hu : IsUnit (row5AmalgSMap (1 - X_f * G_f)) :=
    isUnit_iff_exists.mpr ⟨row5AmalgSMap inv, by rw [← map_mul, hmul1, map_one],
      by rw [← map_mul, hmul2, map_one]⟩
  have hinv : Ring.inverse (row5AmalgSMap (1 - X_f * G_f)) = row5AmalgSMap inv := by
    apply hu.mul_left_cancel
    rw [Ring.mul_inverse_cancel _ hu, ← map_mul, hmul1, map_one]
  rw [hX, hG, centeredResolvent, h1, hinv, ← map_mul, row5AmalgC_SMap, EA_iota]
  exact hexp

lemma row5Amalg_state_eq_vac (x : Row5AmalgAlg) :
    quartetTau (quartetSymModel.E (row5AmalgC x)) = ⟪row5Vac, x.val row5Vac⟫ := by
  rw [← piA_vac_inner, ← detProj_vac, ← mul_apply_eq_comp (piA (row5AmalgC x)),
    ← detProj_mul_val_mul_detProj x, mul_apply_eq_comp, mul_apply_eq_comp, detProj_vac,
    ← detProj_symm, detProj_vac]

/-- Algebraic left action of a word of generators on `AltVec`. -/
def wordLambda : List (A ⊕ MelAlg) → (AltVec →ₗ[ℝ] AltVec)
  | [] => LinearMap.id
  | Sum.inl a :: l => (lambdaA a).comp (wordLambda l)
  | Sum.inr f :: l => (lambdaS f).comp (wordLambda l)

/-- Operator product of a word of generators on `Row5Hilbert`. -/
def wordOp : List (A ⊕ MelAlg) → (Row5Hilbert →L[ℝ] Row5Hilbert)
  | [] => 1
  | Sum.inl a :: l => piA a * wordOp l
  | Sum.inr f :: l => piS f * wordOp l

lemma wordOp_vecH (l : List (A ⊕ MelAlg)) (v : AltVec) :
    wordOp l (vecH v) = vecH (wordLambda l v) := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    cases g with
    | inl a =>
      change piAOp a (wordOp l (vecH v)) = vecH (lambdaA a (wordLambda l v))
      rw [ih, piAOp_vecH]
    | inr f =>
      change piSOp f (wordOp l (vecH v)) = vecH (lambdaS f (wordLambda l v))
      rw [ih, piSOp_vecH]

lemma wordOp_append (l₁ l₂ : List (A ⊕ MelAlg)) :
    wordOp (l₁ ++ l₂) = wordOp l₁ * wordOp l₂ := by
  induction l₁ with
  | nil => simp [wordOp]
  | cons g l₁ ih =>
    cases g with
    | inl a =>
      change piA a * wordOp (l₁ ++ l₂) = (piA a * wordOp l₁) * wordOp l₂
      rw [ih, mul_assoc]
    | inr f =>
      change piS f * wordOp (l₁ ++ l₂) = (piS f * wordOp l₁) * wordOp l₂
      rw [ih, mul_assoc]

lemma equivV_wordLambda (l : List (A ⊕ MelAlg)) {u v : AltVec} (h : EquivV u v) :
    EquivV (wordLambda l u) (wordLambda l v) := by
  induction l with
  | nil => exact h
  | cons g l ih =>
    cases g with
    | inl a => exact equivV_lambdaA a ih
    | inr f => exact equivV_lambdaS f ih

lemma rhoA_wordLambda_comm (a : A) (l : List (A ⊕ MelAlg)) (v : AltVec) :
    EquivV (rhoA a (wordLambda l v)) (wordLambda l (rhoA a v)) := by
  induction l with
  | nil => exact equivV_refl _
  | cons g l ih =>
    cases g with
    | inl a₁ =>
      refine equivV_trans (equivV_symm (equivV_of_ket (φ := (lambdaA a₁).comp (rhoA a))
        (ψ := (rhoA a).comp (lambdaA a₁)) (lambdaA_rhoA_comm_ket a₁ a) _)) ?_
      exact equivV_lambdaA a₁ ih
    | inr f₁ =>
      refine equivV_trans (equivV_symm (equivV_of_ket (φ := (lambdaS f₁).comp (rhoA a))
        (ψ := (rhoA a).comp (lambdaS f₁)) (lambdaS_rhoA_comm_ket f₁ a) _)) ?_
      exact equivV_lambdaS f₁ ih

lemma rhoS_wordLambda_comm (f : MelAlg) (l : List (A ⊕ MelAlg)) (v : AltVec) :
    EquivV (rhoS f (wordLambda l v)) (wordLambda l (rhoS f v)) := by
  induction l with
  | nil => exact equivV_refl _
  | cons g l ih =>
    cases g with
    | inl a₁ =>
      refine equivV_trans (equivV_symm (equivV_of_ket (φ := (lambdaA a₁).comp (rhoS f))
        (ψ := (rhoS f).comp (lambdaA a₁)) (lambdaA_rhoS_comm_ket a₁ f) _)) ?_
      exact equivV_lambdaA a₁ ih
    | inr f₁ =>
      refine equivV_trans (equivV_symm (equivV_of_ket (φ := (lambdaS f₁).comp (rhoS f))
        (ψ := (rhoS f).comp (lambdaS f₁)) (lambdaS_rhoS_comm_ket f₁ f) _)) ?_
      exact equivV_lambdaS f₁ ih

lemma vac_cycle_piA (a : A) (l : List (A ⊕ MelAlg)) :
    ⟪row5Vac, (piA a * wordOp l) row5Vac⟫ = ⟪row5Vac, (wordOp l * piA a) row5Vac⟫ := by
  rw [mul_apply_eq_comp, mul_apply_eq_comp, row5Vac, wordOp_vecH]
  change ⟪vecH (ket (.base 1)), piAOp a (vecH (wordLambda l (ket (.base 1))))⟫ =
    ⟪vecH (ket (.base 1)), wordOp l (piAOp a (vecH (ket (.base 1))))⟫
  rw [piAOp_vecH, piAOp_vecH, wordOp_vecH, inner_vecH, inner_vecH, pairV_vac_lambdaA_eq_rhoA]
  have h1 := rhoA_wordLambda_comm a l (ket (.base 1))
  have h2 := equivV_wordLambda l (rhoA_vac_equiv a)
  rw [pairV_symm, equivV_imp_pairV (equivV_trans h1 h2) (ket (.base 1)), pairV_symm]

lemma vac_cycle_piS (f : MelAlg) (l : List (A ⊕ MelAlg)) :
    ⟪row5Vac, (piS f * wordOp l) row5Vac⟫ = ⟪row5Vac, (wordOp l * piS f) row5Vac⟫ := by
  rw [mul_apply_eq_comp, mul_apply_eq_comp, row5Vac, wordOp_vecH]
  change ⟪vecH (ket (.base 1)), piSOp f (vecH (wordLambda l (ket (.base 1))))⟫ =
    ⟪vecH (ket (.base 1)), wordOp l (piSOp f (vecH (ket (.base 1))))⟫
  rw [piSOp_vecH, piSOp_vecH, wordOp_vecH, inner_vecH, inner_vecH, pairV_vac_lambdaS_eq_rhoS]
  have h1 := rhoS_wordLambda_comm f l (ket (.base 1))
  have h2 := equivV_wordLambda l (rhoS_vac_equiv f)
  rw [pairV_symm, equivV_imp_pairV (equivV_trans h1 h2) (ket (.base 1)), pairV_symm]

lemma vac_tracial_words (l₁ l₂ : List (A ⊕ MelAlg)) :
    ⟪row5Vac, (wordOp l₁ * wordOp l₂) row5Vac⟫ = ⟪row5Vac, (wordOp l₂ * wordOp l₁) row5Vac⟫ := by
  induction l₁ generalizing l₂ with
  | nil => simp [wordOp]
  | cons g l₁ ih =>
    cases g with
    | inl a =>
      calc ⟪row5Vac, (wordOp (Sum.inl a :: l₁) * wordOp l₂) row5Vac⟫
          = ⟪row5Vac, (piA a * wordOp (l₁ ++ l₂)) row5Vac⟫ := by
            rw [wordOp_append]; simp only [wordOp, mul_assoc]
        _ = ⟪row5Vac, (wordOp (l₁ ++ l₂) * piA a) row5Vac⟫ := vac_cycle_piA a (l₁ ++ l₂)
        _ = ⟪row5Vac, (wordOp l₁ * wordOp (l₂ ++ [Sum.inl a])) row5Vac⟫ := by
            rw [wordOp_append, wordOp_append]
            simp only [wordOp, mul_one, mul_assoc]
        _ = ⟪row5Vac, (wordOp (l₂ ++ [Sum.inl a]) * wordOp l₁) row5Vac⟫ := ih (l₂ ++ [Sum.inl a])
        _ = ⟪row5Vac, (wordOp l₂ * wordOp (Sum.inl a :: l₁)) row5Vac⟫ := by
            rw [wordOp_append]
            simp only [wordOp, mul_one, mul_assoc]
    | inr f =>
      calc ⟪row5Vac, (wordOp (Sum.inr f :: l₁) * wordOp l₂) row5Vac⟫
          = ⟪row5Vac, (piS f * wordOp (l₁ ++ l₂)) row5Vac⟫ := by
            rw [wordOp_append]; simp only [wordOp, mul_assoc]
        _ = ⟪row5Vac, (wordOp (l₁ ++ l₂) * piS f) row5Vac⟫ := vac_cycle_piS f (l₁ ++ l₂)
        _ = ⟪row5Vac, (wordOp l₁ * wordOp (l₂ ++ [Sum.inr f])) row5Vac⟫ := by
            rw [wordOp_append, wordOp_append]
            simp only [wordOp, mul_one, mul_assoc]
        _ = ⟪row5Vac, (wordOp (l₂ ++ [Sum.inr f]) * wordOp l₁) row5Vac⟫ := ih (l₂ ++ [Sum.inr f])
        _ = ⟪row5Vac, (wordOp l₂ * wordOp (Sum.inr f :: l₁)) row5Vac⟫ := by
            rw [wordOp_append]
            simp only [wordOp, mul_one, mul_assoc]

lemma adjoin_eq_span_wordOp {T : Row5Hilbert →L[ℝ] Row5Hilbert}
    (hT : T ∈ Algebra.adjoin ℝ (Set.range piA ∪ Set.range piS)) :
    T ∈ Submodule.span ℝ (Set.range wordOp) := by
  induction hT using Algebra.adjoin_induction with
  | mem U hU =>
    rcases hU with ⟨a, rfl⟩ | ⟨f, rfl⟩
    · refine Submodule.subset_span ⟨[Sum.inl a], ?_⟩
      simp [wordOp]
    · refine Submodule.subset_span ⟨[Sum.inr f], ?_⟩
      simp [wordOp]
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ r (Submodule.subset_span ⟨[], rfl⟩)
  | add U V _ _ ihU ihV => exact Submodule.add_mem _ ihU ihV
  | mul U V hU hV ihU ihV =>
    clear hU hV
    induction ihU using Submodule.span_induction with
    | mem X hX =>
      rcases hX with ⟨l₁, rfl⟩
      induction ihV using Submodule.span_induction with
      | mem Y hY =>
        rcases hY with ⟨l₂, rfl⟩
        exact Submodule.subset_span ⟨l₁ ++ l₂, wordOp_append l₁ l₂⟩
      | zero => rw [mul_zero]; exact Submodule.zero_mem _
      | add Y Z _ _ ihY ihZ => rw [mul_add]; exact Submodule.add_mem _ ihY ihZ
      | smul r Y _ ihY => rw [mul_smul_comm]; exact Submodule.smul_mem _ r ihY
    | zero => rw [zero_mul]; exact Submodule.zero_mem _
    | add X Y _ _ ihX ihY => rw [add_mul]; exact Submodule.add_mem _ ihX ihY
    | smul r X _ ihX => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r ihX

/-- Global traciality of `quartetTau ∘ quartetSymModel.E ∘ row5AmalgC` on `Row5AmalgAlg`. -/
theorem row5Amalg_tracial (x y : Row5AmalgAlg) :
    quartetTau (quartetSymModel.E (row5AmalgC (x * y))) =
      quartetTau (quartetSymModel.E (row5AmalgC (y * x))) := by
  rw [row5Amalg_state_eq_vac, row5Amalg_state_eq_vac]
  change ⟪row5Vac, (x.val * y.val) row5Vac⟫ = ⟪row5Vac, (y.val * x.val) row5Vac⟫
  have hadj : ∀ U ∈ Algebra.adjoin ℝ (Set.range piA ∪ Set.range piS),
      ∀ V ∈ Algebra.adjoin ℝ (Set.range piA ∪ Set.range piS),
        ⟪row5Vac, (U * V) row5Vac⟫ = ⟪row5Vac, (V * U) row5Vac⟫ := by
    intro U hU V hV
    have hUs := adjoin_eq_span_wordOp hU
    have hVs := adjoin_eq_span_wordOp hV
    clear hU hV
    induction hUs using Submodule.span_induction with
    | mem X hX =>
      rcases hX with ⟨l₁, rfl⟩
      induction hVs using Submodule.span_induction with
      | mem Y hY =>
        rcases hY with ⟨l₂, rfl⟩
        exact vac_tracial_words l₁ l₂
      | zero => simp
      | add Y Z _ _ ihY ihZ =>
        rw [mul_add, add_mul, _root_.add_apply, _root_.add_apply, inner_add_right,
          inner_add_right, ihY, ihZ]
      | smul r Y _ ihY =>
        rw [mul_smul_comm, smul_mul_assoc, _root_.smul_apply, _root_.smul_apply,
          real_inner_smul_right, real_inner_smul_right, ihY]
    | zero => simp
    | add X Y _ _ ihX ihY =>
      rw [add_mul, mul_add, _root_.add_apply, _root_.add_apply, inner_add_right,
        inner_add_right, ihX, ihY]
    | smul r X _ ihX =>
      rw [smul_mul_assoc, mul_smul_comm, _root_.smul_apply, _root_.smul_apply,
        real_inner_smul_right, real_inner_smul_right, ihX]
  have hright : ∀ U ∈ Algebra.adjoin ℝ (Set.range piA ∪ Set.range piS),
      ⟪row5Vac, (U * y.val) row5Vac⟫ = ⟪row5Vac, (y.val * U) row5Vac⟫ := fun U hU =>
    closure_minimal (t := {V | ⟪row5Vac, (U * V) row5Vac⟫ = ⟪row5Vac, (V * U) row5Vac⟫})
      (fun V hV => hadj U hU V hV) (isClosed_eq (by fun_prop) (by fun_prop)) y.property
  exact closure_minimal
    (t := {U | ⟪row5Vac, (U * y.val) row5Vac⟫ = ⟪row5Vac, (y.val * U) row5Vac⟫}) hright
    (isClosed_eq (by fun_prop) (by fun_prop)) x.property

end ConcreteAmalgModel

/-! ## Section 5: Sanity checks, existential witness, and parameter-free Row 5 reductions -/

section Row5Elimination

/-- First-moment sanity check: the scaled Mellin variable `row5AmalgY` is centered (`τ(Y) = 0`). -/
theorem row5Amalg_mean_Y :
    quartetTau (quartetSymModel.E (row5AmalgC row5AmalgY)) = 0 := by
  rw [row5AmalgY, row5AmalgC_SMap, EA_iota, melExpect_melY, map_zero]

/-- Variance sanity check (§3 Step 5): `Var(Y) = τ(Y²) = β₆² / 2`. -/
theorem row5Amalg_var_Y :
    quartetTau (quartetSymModel.E (row5AmalgC (row5AmalgY ^ 2))) = β₆ ^ 2 / 2 := by
  rw [row5AmalgY, ← map_pow, row5AmalgC_SMap, EA_iota, melExpect_melY_sq, map_smul, quartetTau_one,
    smul_eq_mul, mul_one]

set_option maxHeartbeats 1000000 in -- unifies the subalgebra instances on `Row5AmalgAlg`
/-- Exact moment identity for the concrete Row 5 amalgamated free product model:
`6 * τ((L A + L P * Y * L P)^j) = quartetFreeMoment j` for all `j ≥ 1`. -/
theorem row5Amalg_quartetFreeMoment (j : ℕ) (hj : 1 ≤ j) :
    6 * quartetTau (quartetSymModel.E (row5AmalgC
        ((row5AmalgL ⟨quartetSymModel.A, quartetSymModel.memA⟩ +
          row5AmalgL quartetSymModel.projection * row5AmalgY *
            row5AmalgL quartetSymModel.projection) ^ j))) =
      QuartetFreeMoments.quartetFreeMoment j :=
  quartetFreeMoment_eq_symAmalgModel_trace row5AmalgL continuous_row5AmalgL row5AmalgC
    row5AmalgSfree row5AmalgY row5AmalgY_mem_Sfree row5AmalgSfree_closed
    row5AmalgL_baseEmbed_mem_Sfree row5AmalgC_L row5AmalgC_bimod row5AmalgC_reducedWord
    row5Amalg_center j hj

/-- Second-moment sanity check (§3 Step 5):
`m₂ = 6 * τ((L A + L P * Y * L P)²) = (3 / 64) * ((1 - b)² + b²)`. -/
theorem row5Amalg_second_moment :
    6 * quartetTau (quartetSymModel.E (row5AmalgC
        ((row5AmalgL ⟨quartetSymModel.A, quartetSymModel.memA⟩ +
          row5AmalgL quartetSymModel.projection * row5AmalgY *
            row5AmalgL quartetSymModel.projection) ^ 2))) =
      (3 / 64 : ℝ) * ((1 - (Quartet.qParamB : ℝ)) ^ 2 + (Quartet.qParamB : ℝ) ^ 2) := by
  rw [row5Amalg_quartetFreeMoment 2 (by decide), QuartetWordExpansion.quartetFreeMoment_two]
  ring

set_option maxHeartbeats 1000000 in -- unifies the subalgebra instances on `Row5AmalgAlg`
/-- Complete unconditional witness inhabiting all operator-algebraic and free-probability
hypotheses of `Row5SineSpaceModel.paleyCliqueConst_lt_c68634297_of_symAmalgModel_scaled_basis`
and `paleyCliqueConst_lt_c68634297_of_symAmalgModel_and_uncompressed_centering`. -/
theorem exists_tracial_row5_amalg_model :
    ∃ (M : Type) (_ : NormedRing M) (_ : NormedAlgebra ℝ M) (_ : CompleteSpace M)
      (L : quartetSymModel.dom →ₐ[ℝ] M) (C : M →L[ℝ] quartetSymModel.dom)
      (Sfree : Subalgebra ℝ M) (Y : M),
      Continuous L ∧ Y ∈ Sfree ∧ IsClosed (Sfree : Set M) ∧
      (∀ b : B, L (baseEmbed quartetSymModel b) ∈ Sfree) ∧
      (∀ a, C (L a) = a) ∧
      (∀ a z b, C (L a * z * L b) = a * C z * b) ∧
      (∀ z, ReducedWord L C quartetSymModel.E Sfree z → C z = 0) ∧
      (∀ g : B, ‖g‖ < Quartet.semicircleCauchy β₆ (2 * β₆ + 1) →
        quartetSymModel.E (C (centeredResolvent
          (Y - L (baseEmbed quartetSymModel (baseRTransform (avgCumulant β₆) g)))
          (L (baseEmbed quartetSymModel g)))) = 0) ∧
      (∀ x y : M,
        quartetTau (quartetSymModel.E (C (x * y))) =
          quartetTau (quartetSymModel.E (C (y * x)))) ∧
      quartetTau (quartetSymModel.E (C (Y ^ 2))) = β₆ ^ 2 / 2 ∧
      6 * quartetTau (quartetSymModel.E (C
        ((L ⟨quartetSymModel.A, quartetSymModel.memA⟩ +
          L quartetSymModel.projection * Y * L quartetSymModel.projection) ^ 2))) =
        (3 / 64 : ℝ) * ((1 - (Quartet.qParamB : ℝ)) ^ 2 + (Quartet.qParamB : ℝ) ^ 2) :=
  ⟨Row5AmalgAlg, inferInstance, inferInstance, inferInstance,
    row5AmalgL, row5AmalgC, row5AmalgSfree, row5AmalgY,
    continuous_row5AmalgL, row5AmalgY_mem_Sfree, row5AmalgSfree_closed,
    row5AmalgL_baseEmbed_mem_Sfree, row5AmalgC_L, row5AmalgC_bimod,
    row5AmalgC_reducedWord, row5Amalg_center, row5Amalg_tracial,
    row5Amalg_var_Y, row5Amalg_second_moment⟩

set_option maxHeartbeats 1000000 in -- unifies the subalgebra instances on `Row5AmalgAlg`
/-- Self-contained Row 5 (`0.68634297`) reduction on the concrete tracial amalgamated free
product `Row5AmalgAlg`: all operator-algebraic hypotheses `(M, L, C, Sfree, Y)` are eliminated,
leaving only the symbolic realization into `Row5AmalgAlg` and finite-field `PrimeSineCorner`
marginal/alternating-word centering. -/
theorem paleyCliqueConst_lt_c68634297_of_finite_sineCorner_centering
    (S : SymbolicAmalgSystem) (gA gP : S.Gen .det) (gY : S.Gen .mel)
    (Rmod : Realization S Row5AmalgAlg)
    (hRmod_A : Rmod.evalG .det gA = row5AmalgL ⟨quartetSymModel.A, quartetSymModel.memA⟩)
    (hRmod_P : Rmod.evalG .det gP = row5AmalgL quartetSymModel.projection)
    (hRmod_Y : Rmod.evalG .mel gY = row5AmalgY)
    (hmod_single : ∀ (s : Side) (g : S.Gen s),
      quartetTau (quartetSymModel.E (row5AmalgC (evalCentered Rmod s g))) = 0)
    (hmod_free : ∀ u : List (Sigma S.Gen), IsCyclicallyAlternating u →
      quartetTau (quartetSymModel.E (row5AmalgC (evalCenteredWord Rmod u))) = 0)
    (Rp : ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1), 13 ≤ p →
      Realization S (PrimeSineCorner p hp))
    (hRp_A : ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (hp13 : 13 ≤ p),
      (Rp p hp hp13).evalG .det gA = primeSineCornerCleanA p hp (Quartet.qParamB : ℝ))
    (hRp_P : ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (hp13 : 13 ≤ p),
      (Rp p hp hp13).evalG .det gP = primeSineCornerSignProj p hp)
    (hRp_Y : ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (hp13 : 13 ≤ p),
      (Rp p hp hp13).evalG .mel gY = primeSineCornerMellinY p hp (Quartet.qParamB : ℝ))
    (hmarg_alt : ∀ K' : ℝ, 0 < K' → ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ A₀ : ℝ, 0 < A₀ ∧
      ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N ≤ p → ∀ (hp : p % 4 = 1) (hp13 : 13 ≤ p),
        ∀ j : ℕ, 1 ≤ j → (j : ℝ) ≤ K' * Real.log (Real.log p) →
          let Lmax := 2 * j + 1
          let Dmax := Lmax * max (S.degG .det gA) (max (S.degG .det gP) (S.degG .mel gY))
          let err := (p : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (C₀ * (1 + (j : ℝ)) ^ A₀)
          (∀ b : S.Base, S.degB b ≤ Dmax →
            |sineCornerTrace p hp ((Rp p hp hp13).evalB b) -
              quartetTau (quartetSymModel.E (row5AmalgC (Rmod.evalB b)))| ≤ err) ∧
          (∀ (s : Side) (g : S.Gen s), S.degG s g ≤ Dmax →
            |sineCornerTrace p hp ((Rp p hp hp13).evalG s g) -
              quartetTau (quartetSymModel.E (row5AmalgC (Rmod.evalG s g)))| ≤ err) ∧
          (∀ u : List (Sigma S.Gen),
            IsCyclicallyAlternating u → u.length ≤ Lmax → totalDeg S u ≤ Dmax →
            |sineCornerTrace p hp (evalCenteredWord (Rp p hp hp13) u)| ≤ err)) :
    paleyCliqueConst < ((68634297 / 100000000 : ℝ) : EReal) :=
  paleyCliqueConst_lt_c68634297_of_symAmalgModel_and_uncompressed_centering
    row5AmalgL continuous_row5AmalgL row5AmalgC row5AmalgSfree row5AmalgY
    row5AmalgY_mem_Sfree row5AmalgSfree_closed row5AmalgL_baseEmbed_mem_Sfree
    row5AmalgC_L row5AmalgC_bimod row5AmalgC_reducedWord row5Amalg_center row5Amalg_tracial
    S gA gP gY Rmod hRmod_A hRmod_P hRmod_Y hmod_single hmod_free
    Rp hRp_A hRp_P hRp_Y hmarg_alt

set_option maxHeartbeats 1000000 in -- unifies the subalgebra instances on `Row5AmalgAlg`
/-- Self-contained scaled-basis Row 5 (`0.68634297`) reduction on the concrete tracial
amalgamated free product `Row5AmalgAlg`, carrying the unscaled generators
`(P T_2(s) P, P, Φ_{1,0})` (`paper.tex:1260`) directly without any external `(M, L, C, Sfree, Y)`
parameters. -/
theorem paleyCliqueConst_lt_c68634297_of_finite_sineCorner_scaled_centering
    (S : SymbolicAmalgSystem) (gPT2P gP : S.Gen .det) (gPhi10 : S.Gen .mel)
    (Rmod : Realization S Row5AmalgAlg)
    (hRmod_PT2P : Rmod.evalG .det gPT2P = row5AmalgL quartetSymPT2P)
    (hRmod_P : Rmod.evalG .det gP = row5AmalgL quartetSymModel.projection)
    (hRmod_Phi10 : Rmod.evalG .mel gPhi10 = row5AmalgPhi10)
    (hmod_single : ∀ (s : Side) (g : S.Gen s),
      quartetTau (quartetSymModel.E (row5AmalgC (evalCentered Rmod s g))) = 0)
    (hmod_free : ∀ u : List (Sigma S.Gen), IsCyclicallyAlternating u →
      quartetTau (quartetSymModel.E (row5AmalgC (evalCenteredWord Rmod u))) = 0)
    (Rp : ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1), 13 ≤ p →
      Realization S (PrimeSineCorner p hp))
    (hRp_PT2P : ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (hp13 : 13 ≤ p),
      (Rp p hp hp13).evalG .det gPT2P = primeSineCornerPT2P p hp)
    (hRp_P : ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (hp13 : 13 ≤ p),
      (Rp p hp hp13).evalG .det gP = primeSineCornerSignProj p hp)
    (hRp_Phi10 : ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (hp13 : 13 ≤ p),
      (Rp p hp hp13).evalG .mel gPhi10 = primeSineCornerPhi10 p hp)
    (hmarg_alt : ∀ K' : ℝ, 0 < K' → ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ A₀ : ℝ, 0 < A₀ ∧
      ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N ≤ p → ∀ (hp : p % 4 = 1) (hp13 : 13 ≤ p),
        ∀ j : ℕ, 1 ≤ j → (j : ℝ) ≤ K' * Real.log (Real.log p) →
          let Lmax := 2 * j + 1
          let Dmax :=
            Lmax * max (S.degG .det gPT2P) (max (S.degG .det gP) (S.degG .mel gPhi10))
          let err := (p : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (C₀ * (1 + (j : ℝ)) ^ A₀)
          (∀ b : S.Base, S.degB b ≤ Dmax →
            |sineCornerTrace p hp ((Rp p hp hp13).evalB b) -
              quartetTau (quartetSymModel.E (row5AmalgC (Rmod.evalB b)))| ≤ err) ∧
          (∀ (s : Side) (g : S.Gen s), S.degG s g ≤ Dmax →
            |sineCornerTrace p hp ((Rp p hp hp13).evalG s g) -
              quartetTau (quartetSymModel.E (row5AmalgC (Rmod.evalG s g)))| ≤ err) ∧
          (∀ u : List (Sigma S.Gen),
            IsCyclicallyAlternating u → u.length ≤ Lmax → totalDeg S u ≤ Dmax →
            |sineCornerTrace p hp (evalCenteredWord (Rp p hp hp13) u)| ≤ err)) :
    paleyCliqueConst < ((68634297 / 100000000 : ℝ) : EReal) :=
  paleyCliqueConst_lt_c68634297_of_symAmalgModel_scaled_basis
    row5AmalgL continuous_row5AmalgL row5AmalgC row5AmalgSfree row5AmalgY
    row5AmalgY_mem_Sfree row5AmalgSfree_closed row5AmalgL_baseEmbed_mem_Sfree
    row5AmalgC_L row5AmalgC_bimod row5AmalgC_reducedWord row5Amalg_center row5Amalg_tracial
    S gPT2P gP gPhi10 Rmod hRmod_PT2P hRmod_P
    (by rw [hRmod_Phi10]; exact row5ScaleY_smul_row5AmalgPhi10)
    hmod_single hmod_free Rp hRp_PT2P hRp_P hRp_Phi10 hmarg_alt

end Row5Elimination

end Paley.FreeProb.Row5AmalgFreeProduct
