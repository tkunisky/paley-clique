/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.FreeProb.Rows9And11SixthComparison
import Mathlib.Tactic

/-!
# Rows 9 and 11: a unified witness and the conditional resolvent bridge

The source inclusion route of `Rows9And11VertexRegressionAndSourceSubspace` and the regression
witness of `Rows9And11SixthRegressionFix` were built on different models: the toy
`flipExpectation` has a conditional expectation and `ran P₁ + X ran P₁ ⊆ S_det` but fails the
physical regressions, and `markedMeanPhysical c b` on `ℝ⁹` passes all six regressions but
carries no expectation. This module builds one model with both, proves the operator
inequalities for a general `SubalgDetExpectation`, and wires the subordination form of the
conditional resolvent bound into the inner tests of Rows 9 and 11.

* Section 1, the twirl. For a symmetric involution `J` fixing `ξ` (`SymInvolution`), the twirl
 `E(T) = (T + J T J)/2` is a `SubalgDetExpectation` on every `J`-stable algebra
 (`SymInvolution.expectation`); its fixed algebra is the commutant of `J`. Symmetric elements
 commuting with `J` lie in `A_det` (`isFixedStar_of_commute`), elements anticommuting with
 `J` have `E = 0`, and on the full algebra `S_det` is exactly the fixed space of `J`
 (`mem_fixedCyclicSubspace_top_iff`).
* Section 2, the inequalities, for every `SubalgDetExpectation` preserving a vector state.
 Kadison–Schwarz: `E((a - E a)²) = E(a²) - E(a)²` (`E_centered_sq`), so
 `⟪E(a) x, E(a) x⟫ ≤ ⟪x, E(a²) x⟫` for symmetric `a` and every `x` (`quadForm_E_sq_le`,
 `opLe_E_mul_self`), and `‖E(a) x‖ ≤ ‖a x‖` on `S_det`. Operator Jensen for the inverse,
 without square roots: if `A` is symmetric and positive with `A A⁻¹ = 1`, `G` inverts `E(A)`
 at `x ∈ S_det` and `G x ∈ S_det`, then `⟪x, G x⟫ ≤ ⟪x, E(A⁻¹) x⟫`, from
 `0 ≤ ⟪y, A y⟫` at `y = A⁻¹ x - G x` (`quadForm_inv_E_le_E_inv`). The subordination
 identity: `D ∈ A_det`, `(D - F) R = 1` and `T (D - Σ) = 1` give
 `E(R) = T + T (E(F R) - Σ E(R))` (`E_resolvent_eq`), so the Speicher equation
 `E(F R) = Σ E(R)` gives `E(R) = T`, and `E(R) ≤ T` holds exactly when
 `⟪x, T (E(F R) - Σ E(R)) x⟫ ≤ 0` for all `x` (`opLe_E_resolvent_iff`). With `E(F) = 0`
 and two-sided inverses, `E(R) = D⁻¹ + D⁻¹ E(F R F) D⁻¹` (`E_resolvent_second_order`), so
 `E(F R F) ≤ Σ` gives `E(R) ≤ D⁻¹ + D⁻¹ Σ D⁻¹`.
* Section 3, the transfer. `innerTest_of_conditional_resolvent_and_generators`: generators of
 `A_det` containing `X`, `P₁` ranging in their cyclic subspace, the physical inverse
 represented by `R`, `E(R) ≤ T` and the inner test for `T` give the inner test for the
 physical inverse; the variants take the one-sided subordination criterion, the exact
 subordination equation, or the self-energy bound instead of `E(R) ≤ T`.
* Section 4, the witness. `unifiedPhysical c b` doubles `markedMeanPhysical c b` along
 `ℝ¹⁸ = ℝ⁹ ⊗ ℝ²`: `X`, `B_0 = X² - 1/4` and `Z(f)` act as `T ⊗ 1`, `B_1` as `B_1 ⊗ σ_z`,
 and `ξ = ξ₉ ⊗ (1, 1)/√2`, with all operators diagonal. The doubling is needed: on `ℝ⁹`, `X`
 and `Z(f)` separate the eight coordinates that carry `ξ`, so no expectation fixing them can
 move `B_1` (a remark, not formalized).
* Section 5, the regressions. `unifiedPhysical_regressions`: all six regressions, with the
 values of `markedMeanPhysical`: `‖B_0‖ = max (√3/8) (3c²/4)`,
 `⟪ξ, B_0 ξ⟫ = ⟪ξ, B_1 ξ⟫ = ⟪ξ, X ξ⟫ = 0`, `‖B_0 ξ‖² = ‖B_1 ξ‖² = 3/64`,
 `⟪ξ, Z(id) ξ⟫ = c` and `‖Z(id)‖ ≥ 3c/2`.
* Section 6, the expectation. `unifiedExpectation` is the twirl by `J = 1 ⊗ σ_x` on the full
 algebra of `ℝ¹⁸`, which contains `X`, `B_0`, `B_1`, every `Z(f)` and every inverse. `X`,
 `B_0` and every `Z(f)` lie in `A_det`, and `E(B_1) = 0`, so `B_1 ∉ A_det`. `B_0 ∉ A_det`
 is impossible on any physical space once `X ∈ A_det`, since `B_0 = X² - 1/4`
 (`expectation_B₀_eq_of_fixed_X`); and the face mean `3c²/4` of `B_0` is carried by the
 copies of `e₈`, not by `ξ`, where the mean of `B_0` is `0`. `S_det` is the space of vectors
 with equal copies, `(1 + J)/2` is the orthogonal projection onto it, and both this projection
 and every projection ranging in `closure(alg(X, Z(f)) ξ)` satisfy `ran P₁ + X ran P₁ ⊆ S_det`.
 `unified_witness` collects these facts.
* Section 7, a consistency check. For `A = 1 - t B_1` (`t² < 64/3`), `D = 1`, `F = t B_1`,
 `Σ = t² B_1²` and `T = (1 - Σ)⁻¹`, the exact subordination equation holds, so
 `E((1 - t B_1)⁻¹) = (1 - t² B_1²)⁻¹`, while `(1 - t B_1)⁻¹ ≠ T` for `t ≠ 0`
 (`unified_subordination`).
* Section 8, the rows. `SubordinationInner` collects the subordination data that discharge an
 inner test, and `Row9SubordinationCertificate`, `Row11SubordinationCertificate` replace the
 inner test of the certificates by such data. `Row9SubordinationHypothesis` and
 `Row11SubordinationHypothesis` imply the six-regression hypotheses and give the `0.65785` and
 `0.63299` bounds.

## What is not proved

`unifiedPhysical` is a regression witness: like `markedMeanPhysical`, it does not carry the
genuine edge distribution or vertex law, its higher mixed moments are not compared with the
chart, and no certificate is constructed on it. Its algebra is the full operator algebra, so
the condition that the physical inverse lies in the represented algebra is automatic there and
says nothing about a free-product model. The one-sided subordination criterion is equivalent
to `E(R) ≤ T` and adds no content beyond that reformulation. For every actual physical space,
the subordination data of `SubordinationInner` (a represented algebra with an expectation
fixing `X`, the range of `P₁`, and the comparison `E(R) ≤ T` in any of its forms), the other
certificate fields and the moment bounds of both rows remain open.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.FreeProb.Rows9And11ConditionalResolventBridge

open MeasureTheory Filter Topology TopologicalSpace Set
open Paley.FreeProb Paley.Tree Paley.FreeProb.Rows9And11PhysicalComparisonFix
open Paley.FreeProb.Rows9And11PhysicalVarianceFix
open Paley.FreeProb.Rows9And11UnmarkedRegressionAndSubspace
open Paley.FreeProb.Rows9And11VertexRegressionAndSourceSubspace
open Paley.FreeProb.Rows9And11SixthRegressionFix
open Paley.FreeProb.FiveFaceCliqueBridge
open Paley.FreeProb.CliqueFrameArithmeticBridge Paley.FreeProb.Row9DilatedFaceBridge
open Paley.FreeProb.Row9DilatedComplete Paley.FreeProb.Row9BocaFreeProductRepair
open scoped Matrix RealInnerProductSpace

/-! ## Section 1: the twirl by a symmetric involution -/

section Twirl

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A symmetric involution `J` (`J² = 1`, `J* = J`) fixing the vector `ξ`. -/
structure SymInvolution (ξ : H) where
  J : H →L[ℝ] H
  sq : J * J = 1
  symm : ∀ x y, ⟪J x, y⟫ = ⟪x, J y⟫
  fix : J ξ = ξ

variable {ξ : H} (I : SymInvolution ξ)

theorem SymInvolution.J_J (x : H) : I.J (I.J x) = x := by
  rw [← mul_apply_eq_comp, I.sq, one_apply_eq_self]

/-- Conjugation `T ↦ J T J`, an algebra automorphism of the bounded operators. -/
def SymInvolution.conj : (H →L[ℝ] H) →ₐ[ℝ] (H →L[ℝ] H) where
  toFun T := I.J * T * I.J
  map_one' := by rw [mul_one, I.sq]
  map_mul' S T := by
    rw [show I.J * (S * T) * I.J = I.J * S * (I.J * I.J) * T * I.J by
      rw [I.sq, mul_one]; noncomm_ring]
    noncomm_ring
  map_zero' := by rw [mul_zero, zero_mul]
  map_add' S T := by rw [mul_add, add_mul]
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc, I.sq]

theorem SymInvolution.conj_apply (T : H →L[ℝ] H) : I.conj T = I.J * T * I.J := rfl

theorem SymInvolution.conj_conj (T : H →L[ℝ] H) : I.conj (I.conj T) = T := by
  rw [I.conj_apply, I.conj_apply,
    show I.J * (I.J * T * I.J) * I.J = (I.J * I.J) * T * (I.J * I.J) by noncomm_ring, I.sq,
    one_mul, mul_one]

/-- `J T J = T` exactly when `T` commutes with `J`. -/
theorem SymInvolution.conj_eq_self_of_commute {T : H →L[ℝ] H} (h : I.J * T = T * I.J) :
    I.conj T = T := by
  rw [I.conj_apply, h, mul_assoc, I.sq, mul_one]

/-- `J T J = -T` exactly when `T` anticommutes with `J`. -/
theorem SymInvolution.conj_eq_neg_of_anticommute {T : H →L[ℝ] H} (h : I.J * T = -(T * I.J)) :
    I.conj T = -T := by
  rw [I.conj_apply, h, neg_mul, mul_assoc, I.sq, mul_one]

/-- The twirl `T ↦ (T + J T J)/2`. -/
def SymInvolution.twirl (T : H →L[ℝ] H) : H →L[ℝ] H := (1 / 2 : ℝ) • (T + I.conj T)

theorem SymInvolution.conj_twirl (T : H →L[ℝ] H) : I.conj (I.twirl T) = I.twirl T := by
  rw [SymInvolution.twirl, map_smul, map_add, I.conj_conj, add_comm]

theorem SymInvolution.conj_of_twirl {T : H →L[ℝ] H} (h : I.twirl T = T) : I.conj T = T := by
  rw [← h, I.conj_twirl]

theorem SymInvolution.twirl_of_conj {T : H →L[ℝ] H} (h : I.conj T = T) : I.twirl T = T := by
  rw [SymInvolution.twirl, h]
  module

theorem SymInvolution.twirl_of_conj_neg {T : H →L[ℝ] H} (h : I.conj T = -T) :
    I.twirl T = 0 := by
  rw [SymInvolution.twirl, h, add_neg_cancel, smul_zero]

theorem SymInvolution.inner_conj (T : H →L[ℝ] H) (x y : H) :
    ⟪x, I.conj T y⟫ = ⟪I.J x, T (I.J y)⟫ := by
  rw [I.conj_apply, mul_apply_eq_comp, mul_apply_eq_comp, I.symm]

/-- A subalgebra stable under conjugation by `J`. -/
def SymInvolution.Stable (𝒜 : Subalgebra ℝ (H →L[ℝ] H)) : Prop := ∀ T ∈ 𝒜, I.conj T ∈ 𝒜

theorem SymInvolution.stable_top : I.Stable ⊤ := fun _ _ => Algebra.mem_top

variable {𝒜 : Subalgebra ℝ (H →L[ℝ] H)}

theorem SymInvolution.twirl_mem (h𝒜 : I.Stable 𝒜) {T : H →L[ℝ] H} (hT : T ∈ 𝒜) :
    I.twirl T ∈ 𝒜 :=
  Subalgebra.smul_mem _ (add_mem hT (h𝒜 T hT)) _

/-- The twirl by a symmetric involution fixing `ξ` is a conditional expectation on every
`J`-stable represented algebra, preserving the vector state of `ξ`. Its fixed algebra is the
commutant of `J` in `𝒜`. -/
def SymInvolution.expectation (h𝒜 : I.Stable 𝒜) :
    SubalgDetExpectation (Rows9And11PhysicalVarianceFix.vectorState ξ) 𝒜 where
  E :=
    { toFun := fun X => ⟨I.twirl X, I.twirl_mem h𝒜 X.property⟩
      map_add' := fun X Y => Subtype.ext (by
        change I.twirl (X + Y : H →L[ℝ] H) = I.twirl X + I.twirl Y
        rw [SymInvolution.twirl, SymInvolution.twirl, SymInvolution.twirl, map_add]; module)
      map_smul' := fun c X => Subtype.ext (by
        change I.twirl (c • (X : H →L[ℝ] H)) = c • I.twirl X
        rw [SymInvolution.twirl, SymInvolution.twirl, map_smul]; module) }
  positive X h x := by
    change 0 ≤ ⟪x, I.twirl (X : H →L[ℝ] H) x⟫
    rw [SymInvolution.twirl, smul_apply, add_apply, real_inner_smul_right, inner_add_right,
      I.inner_conj]
    have := h x
    have := h (I.J x)
    positivity
  symm X h x y := by
    change ⟪I.twirl (X : H →L[ℝ] H) x, y⟫ = ⟪x, I.twirl (X : H →L[ℝ] H) y⟫
    have e1 : ⟪I.conj (X : H →L[ℝ] H) x, y⟫ = ⟪x, I.conj (X : H →L[ℝ] H) y⟫ := by
      rw [real_inner_comm, I.inner_conj, ← h, real_inner_comm, ← I.inner_conj]
    simp only [SymInvolution.twirl, smul_apply, add_apply, real_inner_smul_left,
      real_inner_smul_right, inner_add_left, inner_add_right, e1, h x y]
  unital := Subtype.ext (by
    change I.twirl 1 = 1
    exact I.twirl_of_conj (map_one _))
  idem X := Subtype.ext (by
    change I.twirl (I.twirl X) = I.twirl X
    exact I.twirl_of_conj (I.conj_twirl X))
  left D hD X := Subtype.ext (by
    have hD' : I.conj (D : H →L[ℝ] H) = D := I.conj_of_twirl (congrArg Subtype.val hD)
    change I.twirl ((D : H →L[ℝ] H) * X) = (D : H →L[ℝ] H) * I.twirl X
    rw [SymInvolution.twirl, SymInvolution.twirl, map_mul, hD', ← mul_add]
    exact (ContinuousLinearMap.comp_smul _ _ _).symm)
  right D hD X := Subtype.ext (by
    have hD' : I.conj (D : H →L[ℝ] H) = D := I.conj_of_twirl (congrArg Subtype.val hD)
    change I.twirl ((X : H →L[ℝ] H) * D) = I.twirl X * (D : H →L[ℝ] H)
    rw [SymInvolution.twirl, SymInvolution.twirl, map_mul, hD', ← add_mul]
    exact (ContinuousLinearMap.smul_comp _ _ _).symm)
  trace X := by
    change Rows9And11PhysicalVarianceFix.vectorState ξ (I.twirl X) =
      Rows9And11PhysicalVarianceFix.vectorState ξ X
    rw [SymInvolution.twirl, map_smul, map_add, Rows9And11PhysicalVarianceFix.vectorState_apply,
      Rows9And11PhysicalVarianceFix.vectorState_apply,
      I.inner_conj, I.fix, smul_eq_mul]
    ring

theorem SymInvolution.expectation_coe (h𝒜 : I.Stable 𝒜) (X : 𝒜) :
    ((I.expectation h𝒜).E X : H →L[ℝ] H) = I.twirl X := rfl

/-- A symmetric element of `𝒜` commuting with `J` lies in `A_det`. -/
theorem SymInvolution.isFixedStar_of_commute (h𝒜 : I.Stable 𝒜) {a : 𝒜}
    (hc : I.J * (a : H →L[ℝ] H) = (a : H →L[ℝ] H) * I.J) (hs : SymOp (a : H →L[ℝ] H)) :
    IsFixedStar (I.expectation h𝒜) a :=
  isFixedStar_of_symm _ (Subtype.ext (I.twirl_of_conj (I.conj_eq_self_of_commute hc))) hs

/-- An element of `𝒜` anticommuting with `J` has conditional expectation `0`. -/
theorem SymInvolution.expectation_eq_zero_of_anticommute (h𝒜 : I.Stable 𝒜) {a : 𝒜}
    (hc : I.J * (a : H →L[ℝ] H) = -((a : H →L[ℝ] H) * I.J)) :
    (I.expectation h𝒜).E a = 0 :=
  Subtype.ext (I.twirl_of_conj_neg (I.conj_eq_neg_of_anticommute hc))

theorem SymInvolution.conj_rankOne {u w : H} (hu : I.J u = u) (hw : I.J w = w) :
    I.conj ((innerSL ℝ u).smulRight w) = (innerSL ℝ u).smulRight w := by
  ext x
  rw [I.conj_apply, mul_apply_eq_comp, mul_apply_eq_comp, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, innerSL_apply_apply, map_smul, hw,
    ← I.symm, hu]

/-- On the full algebra, `S_det = closure(A_det ξ)` is exactly the fixed space of `J`. -/
theorem SymInvolution.mem_fixedCyclicSubspace_top_iff (hξ : ‖ξ‖ = 1) (v : H) :
    v ∈ fixedCyclicSubspace (I.expectation I.stable_top) ↔ I.J v = v := by
  constructor
  · intro hv
    have h := clm_eq_zero_of_mem_closure_span (I.J - 1) (fun y hy => by
      obtain ⟨a, ha, -, rfl⟩ := hy
      have hc : I.conj (a : H →L[ℝ] H) = a := I.conj_of_twirl (congrArg Subtype.val ha)
      have h1 : (I.conj (a : H →L[ℝ] H)) ξ = (a : H →L[ℝ] H) ξ := by rw [hc]
      rw [I.conj_apply, mul_apply_eq_comp, mul_apply_eq_comp, I.fix] at h1
      rw [sub_apply, one_apply_eq_self, sub_eq_zero, h1]) hv
    rwa [sub_apply, one_apply_eq_self, sub_eq_zero] at h
  · intro hv
    have hs : ⟪ξ, ξ⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hξ, one_pow]
    refine Submodule.le_topologicalClosure _ (Submodule.subset_span
      ⟨⟨(innerSL ℝ ξ).smulRight v, Algebra.mem_top⟩,
        Subtype.ext (I.twirl_of_conj (I.conj_rankOne I.fix hv)),
        ⟨⟨(innerSL ℝ v).smulRight ξ, Algebra.mem_top⟩,
          Subtype.ext (I.twirl_of_conj (I.conj_rankOne hv I.fix)), fun x z => ?_⟩, ?_⟩)
    · simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
        real_inner_smul_left, real_inner_smul_right]
      rw [real_inner_comm x ξ]
      ring
    · simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, hs, one_smul]

end Twirl

/-! ## Section 2: Kadison–Schwarz, operator Jensen, and the resolvent identities -/

section ResolventBounds

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {𝒜 : Subalgebra ℝ (H →L[ℝ] H)} {ξ : H}
variable (C : SubalgDetExpectation (Rows9And11PhysicalVarianceFix.vectorState ξ) 𝒜)

/-- The algebraic core of Kadison–Schwarz: `E((a - E a)²) = E(a²) - E(a)²`, by bimodularity
and `E(E a) = E a`. -/
theorem E_centered_sq (a : 𝒜) :
    C.E ((a - C.E a) * (a - C.E a)) = C.E (a * a) - C.E a * C.E a := by
  have hE : C.E (C.E a) = C.E a := C.idem a
  have h1 : C.E (a * C.E a) = C.E a * C.E a := C.right _ hE a
  have h2 : C.E (C.E a * a) = C.E a * C.E a := C.left _ hE a
  have h3 : C.E (C.E a * C.E a) = C.E a * C.E a := by rw [C.left _ hE, hE]
  rw [sub_mul, mul_sub, mul_sub, map_sub, map_sub, map_sub, h1, h2, h3]
  abel

/-- Kadison–Schwarz: for symmetric `a ∈ 𝒜` and every `x`,
`⟪E(a) x, E(a) x⟫ ≤ ⟪x, E(a²) x⟫`. -/
theorem quadForm_E_sq_le (a : 𝒜) (hs : SymOp (a : H →L[ℝ] H)) (x : H) :
    ⟪(C.E a : H →L[ℝ] H) x, (C.E a : H →L[ℝ] H) x⟫ ≤ ⟪x, (C.E (a * a) : H →L[ℝ] H) x⟫ := by
  have hEs := C.symm a hs
  have hbs : SymOp ((a - C.E a : 𝒜) : H →L[ℝ] H) := fun x y => by
    simp only [Subalgebra.coe_sub, sub_apply, inner_sub_left, inner_sub_right, hs x y, hEs x y]
  have hpos : PosOp (((a - C.E a) * (a - C.E a) : 𝒜) : H →L[ℝ] H) := fun x => by
    rw [Subalgebra.coe_mul, mul_apply_eq_comp, ← hbs]
    exact real_inner_self_nonneg
  have h := C.positive _ hpos x
  rw [E_centered_sq, Subalgebra.coe_sub, sub_apply, inner_sub_right, Subalgebra.coe_mul,
    mul_apply_eq_comp, ← hEs x] at h
  linarith

/-- Kadison–Schwarz as an operator inequality: `E(a)² ≤ E(a²)`. -/
theorem opLe_E_mul_self (a : 𝒜) (hs : SymOp (a : H →L[ℝ] H)) :
    OpLe ((C.E a * C.E a : 𝒜) : H →L[ℝ] H) (C.E (a * a) : H →L[ℝ] H) := fun x => by
  rw [Subalgebra.coe_mul, mul_apply_eq_comp, ← C.symm a hs x]
  exact quadForm_E_sq_le C a hs x

/-- Kadison–Schwarz on `S_det`: `‖E(a) x‖ ≤ ‖a x‖` for symmetric `a ∈ 𝒜` and `x ∈ S_det`. -/
theorem norm_E_apply_le_on_fixedCyclicSubspace (a : 𝒜) (hs : SymOp (a : H →L[ℝ] H)) {x : H}
    (hx : x ∈ fixedCyclicSubspace C) :
    ‖(C.E a : H →L[ℝ] H) x‖ ≤ ‖(a : H →L[ℝ] H) x‖ := by
  have h := quadForm_E_sq_le C a hs x
  rw [← inner_eq_of_mem_fixedCyclicSubspace C (a * a) hx hx, Subalgebra.coe_mul,
    mul_apply_eq_comp, ← hs, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

/-- Operator Jensen for the inverse on `S_det`, with no square roots: if `A ∈ 𝒜` is
symmetric and positive with right inverse `A⁻¹ ∈ 𝒜`, and `G` inverts `E(A)` on `x ∈ S_det`
with `G x ∈ S_det`, then `⟪x, G x⟫ ≤ ⟪x, E(A⁻¹) x⟫`. Proof: `0 ≤ ⟪y, A y⟫` for
`y = A⁻¹ x - G x`, and on `S_det` the forms of `A⁻¹` and `A` are those of `E(A⁻¹)` and
`E(A)`. -/
theorem quadForm_inv_E_le_E_inv {A Ainv : 𝒜} {G : H →L[ℝ] H} (hs : SymOp (A : H →L[ℝ] H))
    (hp : PosOp (A : H →L[ℝ] H)) (hinv : ∀ x, (A : H →L[ℝ] H) ((Ainv : H →L[ℝ] H) x) = x)
    {x : H} (hG : (C.E A : H →L[ℝ] H) (G x) = x) (hx : x ∈ fixedCyclicSubspace C)
    (hu : G x ∈ fixedCyclicSubspace C) :
    ⟪x, G x⟫ ≤ ⟪x, (C.E Ainv : H →L[ℝ] H) x⟫ := by
  have h := hp ((Ainv : H →L[ℝ] H) x - G x)
  rw [map_sub, hinv, inner_sub_left, inner_sub_right, inner_sub_right] at h
  have e1 : ⟪(Ainv : H →L[ℝ] H) x, (A : H →L[ℝ] H) (G x)⟫ = ⟪x, G x⟫ := by rw [← hs, hinv]
  have e2 : ⟪(Ainv : H →L[ℝ] H) x, x⟫ = ⟪x, (C.E Ainv : H →L[ℝ] H) x⟫ := by
    rw [real_inner_comm, inner_eq_of_mem_fixedCyclicSubspace C Ainv hx hx]
  have e3 : ⟪G x, (A : H →L[ℝ] H) (G x)⟫ = ⟪G x, x⟫ := by
    rw [inner_eq_of_mem_fixedCyclicSubspace C A hu hu, hG]
  rw [e1, e2, e3] at h
  linarith [real_inner_comm x (G x)]

/-- Operator Jensen with `G ∈ A_det`, which keeps `S_det` invariant. -/
theorem quadForm_inv_E_le_E_inv_of_fixed {A Ainv G : 𝒜} (hs : SymOp (A : H →L[ℝ] H))
    (hp : PosOp (A : H →L[ℝ] H)) (hinv : ∀ x, (A : H →L[ℝ] H) ((Ainv : H →L[ℝ] H) x) = x)
    (hGf : IsFixedStar C G) (hG : ∀ x, (C.E A : H →L[ℝ] H) ((G : H →L[ℝ] H) x) = x) {x : H}
    (hx : x ∈ fixedCyclicSubspace C) :
    ⟪x, (G : H →L[ℝ] H) x⟫ ≤ ⟪x, (C.E Ainv : H →L[ℝ] H) x⟫ :=
  quadForm_inv_E_le_E_inv C hs hp hinv (hG x) hx (apply_mem_fixedCyclicSubspace C hGf hx)

/-- The exact subordination identity: if `D ∈ A_det`, `(D - F) R = 1` and `T (D - Σ) = 1`,
then `E(R) = T + T (E(F R) - Σ E(R))`. Neither `E(F) = 0` nor `Σ ∈ A_det` is needed. -/
theorem E_resolvent_eq {D F Sig T R : 𝒜} (hD : C.E D = D) (hR : (D - F) * R = 1)
    (hT : T * (D - Sig) = 1) : C.E R = T + T * (C.E (F * R) - Sig * C.E R) := by
  have hDR : D * R = 1 + F * R := by rw [← hR, sub_mul, sub_add_cancel]
  have h1 : D * C.E R = 1 + C.E (F * R) := by rw [← C.left D hD, hDR, map_add, C.unital]
  calc C.E R = T * (D - Sig) * C.E R := by rw [hT, one_mul]
    _ = T * (D * C.E R) - T * (Sig * C.E R) := by simp only [mul_sub, sub_mul, mul_assoc]
    _ = _ := by rw [h1, mul_add, mul_one, mul_sub]; abel

/-- The Speicher subordination equation `E(F R) = Σ E(R)` gives `E((D - F)⁻¹) = (D - Σ)⁻¹`
exactly. -/
theorem E_resolvent_eq_of_subordination {D F Sig T R : 𝒜} (hD : C.E D = D)
    (hR : (D - F) * R = 1) (hT : T * (D - Sig) = 1) (hsub : C.E (F * R) = Sig * C.E R) :
    C.E R = T := by
  rw [E_resolvent_eq C hD hR hT, hsub, sub_self, mul_zero, add_zero]

/-- The exact one-sided criterion: `E(R) ≤ T` if and only if
`⟪x, T (E(F R) - Σ E(R)) x⟫ ≤ 0` for every `x`. -/
theorem opLe_E_resolvent_iff {D F Sig T R : 𝒜} (hD : C.E D = D) (hR : (D - F) * R = 1)
    (hT : T * (D - Sig) = 1) :
    OpLe (C.E R : H →L[ℝ] H) (T : H →L[ℝ] H) ↔
      ∀ x, ⟪x, ((T * (C.E (F * R) - Sig * C.E R) : 𝒜) : H →L[ℝ] H) x⟫ ≤ 0 := by
  set K := T * (C.E (F * R) - Sig * C.E R) with hK
  have hid : C.E R = T + K := E_resolvent_eq C hD hR hT
  have key : ∀ x, ⟪x, (C.E R : H →L[ℝ] H) x⟫ =
      ⟪x, (T : H →L[ℝ] H) x⟫ + ⟪x, (K : H →L[ℝ] H) x⟫ := fun x => by
    rw [hid, Subalgebra.coe_add, add_apply, inner_add_right]
  constructor
  · intro h x
    have := h x
    rw [key] at this
    linarith
  · intro h x
    rw [key]
    linarith [h x]

/-- The second-order resolvent identity: if `D⁻¹ ∈ A_det` is a two-sided inverse of `D`,
`R` a two-sided inverse of `D - F` and `E(F) = 0`, then
`E(R) = D⁻¹ + D⁻¹ E(F R F) D⁻¹`. -/
theorem E_resolvent_second_order {D F R Dinv : 𝒜} (hF : C.E F = 0) (hDinv : C.E Dinv = Dinv)
    (h1 : Dinv * D = 1) (h2 : D * Dinv = 1) (hR1 : (D - F) * R = 1) (hR2 : R * (D - F) = 1) :
    C.E R = Dinv + Dinv * C.E (F * R * F) * Dinv := by
  have e1 : R = Dinv + Dinv * F * R := by
    calc R = Dinv * D * R := by rw [h1, one_mul]
      _ = Dinv * ((D - F) * R) + Dinv * F * R := by simp only [mul_sub, sub_mul, mul_assoc]; abel
      _ = _ := by rw [hR1, mul_one]
  have e2 : R = Dinv + R * F * Dinv := by
    calc R = R * (D * Dinv) := by rw [h2, mul_one]
      _ = R * (D - F) * Dinv + R * F * Dinv := by simp only [mul_sub, sub_mul, mul_assoc]; abel
      _ = _ := by rw [hR2, one_mul]
  have e3 : R = Dinv + Dinv * F * Dinv + Dinv * (F * R * F) * Dinv := by
    calc R = Dinv + Dinv * F * R := e1
      _ = Dinv + Dinv * F * (Dinv + R * F * Dinv) := by rw [← e2]
      _ = _ := by simp only [mul_add, mul_assoc]; abel
  have k1 : C.E (Dinv * F * Dinv) = 0 := by
    rw [C.right _ hDinv, C.left _ hDinv, hF, mul_zero, zero_mul]
  have k2 : C.E (Dinv * (F * R * F) * Dinv) = Dinv * C.E (F * R * F) * Dinv := by
    rw [C.right _ hDinv, C.left _ hDinv]
  conv_lhs => rw [e3]
  rw [map_add, map_add, hDinv, k1, k2, add_zero]

/-- The self-energy upper comparison: in the setting of `E_resolvent_second_order`, with
`D⁻¹` symmetric, `E(F R F) ≤ Σ` gives `E(R) ≤ D⁻¹ + D⁻¹ Σ D⁻¹`. -/
theorem opLe_E_resolvent_of_selfEnergy_le {D F R Dinv : 𝒜} (hF : C.E F = 0)
    (hDinv : C.E Dinv = Dinv) (h1 : Dinv * D = 1) (h2 : D * Dinv = 1) (hR1 : (D - F) * R = 1)
    (hR2 : R * (D - F) = 1) (hsym : SymOp (Dinv : H →L[ℝ] H)) {Sig : H →L[ℝ] H}
    (hle : OpLe (C.E (F * R * F) : H →L[ℝ] H) Sig) :
    OpLe (C.E R : H →L[ℝ] H) ((Dinv : H →L[ℝ] H) + (Dinv : H →L[ℝ] H) * Sig * Dinv) := by
  intro x
  rw [E_resolvent_second_order C hF hDinv h1 h2 hR1 hR2]
  simp only [Subalgebra.coe_add, Subalgebra.coe_mul, add_apply, mul_apply_eq_comp,
    inner_add_right]
  have a1 := hsym x ((C.E (F * R * F) : H →L[ℝ] H) ((Dinv : H →L[ℝ] H) x))
  have a2 := hsym x (Sig ((Dinv : H →L[ℝ] H) x))
  linarith [hle ((Dinv : H →L[ℝ] H) x)]

end ResolventBounds

/-! ## Section 3: the inner test from subordination and generators -/

section InnerTransfer

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {𝒜 : Subalgebra ℝ (H →L[ℝ] H)} {ξ : H}
variable (C : SubalgDetExpectation (Rows9And11PhysicalVarianceFix.vectorState ξ) 𝒜)

/-- The inner test for the physical inverse from generators: if `W ⊆ A_det` contains `X`,
`P₁` ranges in `closure(alg(W) ξ)`, the physical inverse is `R ∈ 𝒜`, `E(R) ≤ T`, and `T`
passes the inner test, then the physical inverse passes it. -/
theorem innerTest_of_conditional_resolvent_and_generators {W : Set 𝒜}
    (hW : ∀ a ∈ W, IsFixedStar C a) {Xa : 𝒜} (hX : Xa ∈ W) {P₁ T : H →L[ℝ] H}
    (hP : ∀ x, P₁ x ∈ wordCyclicSubspace (ξ := ξ) W) {Ainv : H → H} (R : 𝒜)
    (hR : ∀ x, Ainv x = (R : H →L[ℝ] H) x) (hle : OpLe (C.E R : H →L[ℝ] H) T)
    {N : Matrix (Fin 2) (Fin 2) ℝ}
    (hT : ∀ v, let w := diagAct P₁ v
      ⟪sourceRow (Xa : H →L[ℝ] H) w, T (sourceRow (Xa : H →L[ℝ] H) w)⟫ ≤ ⟪w, matrixLift N w⟫) :
    ∀ v, let w := diagAct P₁ v
      ⟪sourceRow (Xa : H →L[ℝ] H) w, Ainv (sourceRow (Xa : H →L[ℝ] H) w)⟫ ≤
        ⟪w, matrixLift N w⟫ := fun v => by
  dsimp only
  rw [hR]
  exact (quadForm_le_of_opLe_on_fixedCyclicSubspace C hle
    (sourceRow_mem_of_generators C hW hX hP v)).trans (hT v)

/-- The inner test from the one-sided subordination criterion: `D ∈ A_det`,
`(D - F) R = 1`, `T (D - Σ) = 1` and `⟪x, T (E(F R) - Σ E(R)) x⟫ ≤ 0`. -/
theorem innerTest_of_subordination_and_generators {W : Set 𝒜}
    (hW : ∀ a ∈ W, IsFixedStar C a) {Xa : 𝒜} (hX : Xa ∈ W) {P₁ : H →L[ℝ] H}
    (hP : ∀ x, P₁ x ∈ wordCyclicSubspace (ξ := ξ) W) {Ainv : H → H} {D F Sig T R : 𝒜}
    (hR : ∀ x, Ainv x = (R : H →L[ℝ] H) x) (hD : C.E D = D) (hres : (D - F) * R = 1)
    (hTinv : T * (D - Sig) = 1)
    (hside : ∀ x, ⟪x, ((T * (C.E (F * R) - Sig * C.E R) : 𝒜) : H →L[ℝ] H) x⟫ ≤ 0)
    {N : Matrix (Fin 2) (Fin 2) ℝ}
    (hT : ∀ v, let w := diagAct P₁ v
      ⟪sourceRow (Xa : H →L[ℝ] H) w, (T : H →L[ℝ] H) (sourceRow (Xa : H →L[ℝ] H) w)⟫ ≤
        ⟪w, matrixLift N w⟫) :
    ∀ v, let w := diagAct P₁ v
      ⟪sourceRow (Xa : H →L[ℝ] H) w, Ainv (sourceRow (Xa : H →L[ℝ] H) w)⟫ ≤
        ⟪w, matrixLift N w⟫ :=
  innerTest_of_conditional_resolvent_and_generators C hW hX hP R hR
    ((opLe_E_resolvent_iff C hD hres hTinv).mpr hside) hT

/-- The inner test from the exact Speicher subordination equation `E(F R) = Σ E(R)`. -/
theorem innerTest_of_subordination_eq_and_generators {W : Set 𝒜}
    (hW : ∀ a ∈ W, IsFixedStar C a) {Xa : 𝒜} (hX : Xa ∈ W) {P₁ : H →L[ℝ] H}
    (hP : ∀ x, P₁ x ∈ wordCyclicSubspace (ξ := ξ) W) {Ainv : H → H} {D F Sig T R : 𝒜}
    (hR : ∀ x, Ainv x = (R : H →L[ℝ] H) x) (hD : C.E D = D) (hres : (D - F) * R = 1)
    (hTinv : T * (D - Sig) = 1) (hsub : C.E (F * R) = Sig * C.E R)
    {N : Matrix (Fin 2) (Fin 2) ℝ}
    (hT : ∀ v, let w := diagAct P₁ v
      ⟪sourceRow (Xa : H →L[ℝ] H) w, (T : H →L[ℝ] H) (sourceRow (Xa : H →L[ℝ] H) w)⟫ ≤
        ⟪w, matrixLift N w⟫) :
    ∀ v, let w := diagAct P₁ v
      ⟪sourceRow (Xa : H →L[ℝ] H) w, Ainv (sourceRow (Xa : H →L[ℝ] H) w)⟫ ≤
        ⟪w, matrixLift N w⟫ :=
  innerTest_of_conditional_resolvent_and_generators C hW hX hP R hR
    (by rw [E_resolvent_eq_of_subordination C hD hres hTinv hsub]; exact fun x => le_rfl) hT

/-- The inner test from the self-energy bound `E(F R F) ≤ Σ`, with
`T = D⁻¹ + D⁻¹ Σ D⁻¹`. -/
theorem innerTest_of_selfEnergy_and_generators {W : Set 𝒜}
    (hW : ∀ a ∈ W, IsFixedStar C a) {Xa : 𝒜} (hX : Xa ∈ W) {P₁ : H →L[ℝ] H}
    (hP : ∀ x, P₁ x ∈ wordCyclicSubspace (ξ := ξ) W) {Ainv : H → H} {D F R Dinv : 𝒜}
    (hR : ∀ x, Ainv x = (R : H →L[ℝ] H) x) (hF : C.E F = 0) (hDinv : C.E Dinv = Dinv)
    (h1 : Dinv * D = 1) (h2 : D * Dinv = 1) (hR1 : (D - F) * R = 1) (hR2 : R * (D - F) = 1)
    (hsym : SymOp (Dinv : H →L[ℝ] H)) {Sig : H →L[ℝ] H}
    (hle : OpLe (C.E (F * R * F) : H →L[ℝ] H) Sig) {N : Matrix (Fin 2) (Fin 2) ℝ}
    (hT : ∀ v, let w := diagAct P₁ v
      ⟪sourceRow (Xa : H →L[ℝ] H) w,
        ((Dinv : H →L[ℝ] H) + (Dinv : H →L[ℝ] H) * Sig * Dinv) (sourceRow (Xa : H →L[ℝ] H) w)⟫ ≤
        ⟪w, matrixLift N w⟫) :
    ∀ v, let w := diagAct P₁ v
      ⟪sourceRow (Xa : H →L[ℝ] H) w, Ainv (sourceRow (Xa : H →L[ℝ] H) w)⟫ ≤
        ⟪w, matrixLift N w⟫ :=
  innerTest_of_conditional_resolvent_and_generators C hW hX hP R hR
    (opLe_E_resolvent_of_selfEnergy_le C hF hDinv h1 h2 hR1 hR2 hsym hle) hT

end InnerTransfer

/-! ## Section 4: the doubled witness on `ℝ¹⁸` -/

section Witness

/-- The doubled space `ℝ¹⁸`: coordinate `i` is a copy of the coordinate `i % 9` of `ℝ⁹`. -/
abbrev Q18 : Type := EuclideanSpace ℝ (Fin 18)

/-- The `ℝ⁹` coordinate of each coordinate of `ℝ¹⁸`. -/
def base : Fin 18 → Fin 9 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 0, 1, 2, 3, 4, 5, 6, 7, 8]

/-- The sheet sign, `+1` on the first copy and `-1` on the second. -/
def sheet : Fin 18 → ℝ := ![1, 1, 1, 1, 1, 1, 1, 1, 1, -1, -1, -1, -1, -1, -1, -1, -1, -1]

/-- The sheet swap `i ↦ i ± 9`. -/
def swapFun : Fin 18 → Fin 18 :=
  ![9, 10, 11, 12, 13, 14, 15, 16, 17, 0, 1, 2, 3, 4, 5, 6, 7, 8]

theorem swapFun_involutive : Function.Involutive swapFun := by
  intro i
  fin_cases i <;> rfl

/-- The sheet swap as a permutation. -/
def swapPerm : Equiv.Perm (Fin 18) := Function.Involutive.toPerm swapFun swapFun_involutive

theorem base_swapFun (i : Fin 18) : base (swapFun i) = base i := by
  fin_cases i <;> rfl

theorem sheet_swapFun (i : Fin 18) : sheet (swapFun i) = -sheet i := by
  fin_cases i <;> simp [sheet, swapFun]

theorem ofLp_dOp {n : ℕ} (d : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (dOp d x).ofLp i = d i * x.ofLp i := by
  simp [dOp, Matrix.mulVec_diagonal]

theorem dOp_add {n : ℕ} (d e : Fin n → ℝ) : dOp (d + e) = dOp d + dOp e := by
  rw [dOp, dOp, dOp, ← map_add, Matrix.diagonal_add]
  rfl

theorem dOp_smul {n : ℕ} (r : ℝ) (d : Fin n → ℝ) : dOp (r • d) = r • dOp d := by
  rw [dOp, dOp, Matrix.diagonal_smul, map_smul]

theorem dOp_neg {n : ℕ} (d : Fin n → ℝ) : dOp (-d) = -dOp d := by
  rw [show -d = (-1 : ℝ) • d by simp, dOp_smul]
  exact neg_one_smul ℝ (dOp d)

/-- `|d i| ≤ ‖diag(d)‖`. -/
theorem abs_le_norm_dOp {n : ℕ} (d : Fin n → ℝ) (i : Fin n) : |d i| ≤ ‖dOp d‖ := by
  refine abs_le.mpr ⟨?_, le_norm_dOp d i⟩
  have h := le_norm_dOp (-d) i
  rw [dOp_neg, norm_neg, Pi.neg_apply] at h
  linarith

/-- The swap `J = 1 ⊗ σ_x` exchanging the two copies. -/
def swapJ : Q18 →L[ℝ] Q18 :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.of fun i j => if j = swapFun i then 1 else 0)

theorem ofLp_swapJ (x : Q18) (i : Fin 18) : (swapJ x).ofLp i = x.ofLp (swapFun i) := by
  simp [swapJ, Matrix.mulVec, dotProduct]

theorem swapJ_mul_self : swapJ * swapJ = 1 := by
  ext x : 1
  refine PiLp.ext fun i => ?_
  rw [mul_apply_eq_comp, one_apply_eq_self, ofLp_swapJ, ofLp_swapJ, swapFun_involutive]

theorem swapJ_symm (x y : Q18) : ⟪swapJ x, y⟫ = ⟪x, swapJ y⟫ := by
  simp only [PiLp.inner_apply, ofLp_swapJ, RCLike.inner_apply, conj_trivial]
  exact Fintype.sum_equiv swapPerm _ _ fun i => by
    simp [swapPerm, swapFun_involutive i, mul_comm]

/-- `J diag(d) = diag(d ∘ swap) J`. -/
theorem swapJ_mul_dOp (d : Fin 18 → ℝ) : swapJ * dOp d = dOp (d ∘ swapFun) * swapJ := by
  ext x : 1
  refine PiLp.ext fun i => ?_
  simp only [mul_apply_eq_comp, ofLp_swapJ, ofLp_dOp, Function.comp_apply]

theorem swapJ_commute_dOp {d : Fin 18 → ℝ} (hd : ∀ i, d (swapFun i) = d i) :
    swapJ * dOp d = dOp d * swapJ := by
  rw [swapJ_mul_dOp]
  congr 2
  funext i
  exact hd i

theorem swapJ_anticommute_dOp {d : Fin 18 → ℝ} (hd : ∀ i, d (swapFun i) = -d i) :
    swapJ * dOp d = -(dOp d * swapJ) := by
  rw [swapJ_mul_dOp, show d ∘ swapFun = -d from funext hd, dOp_neg]
  exact neg_mul (dOp d) swapJ

/-- The lift `d ∘ base` of a diagonal on `ℝ⁹` is swap invariant. -/
theorem lift_swapFun (d : Fin 9 → ℝ) (i : Fin 18) :
    (d ∘ base) (swapFun i) = (d ∘ base) i := by
  simp only [Function.comp_apply, base_swapFun]

/-- The unit vector `ξ`: weight `1/4` on the sixteen copies of the first eight coordinates. -/
def ξ18 : Q18 := WithLp.toLp 2
  ![1 / 4, 1 / 4, 1 / 4, 1 / 4, 1 / 4, 1 / 4, 1 / 4, 1 / 4, 0,
    1 / 4, 1 / 4, 1 / 4, 1 / 4, 1 / 4, 1 / 4, 1 / 4, 1 / 4, 0]

theorem swapJ_ξ18 : swapJ ξ18 = ξ18 := by
  refine PiLp.ext fun i => ?_
  rw [ofLp_swapJ]
  fin_cases i <;> simp [ξ18, swapFun]

theorem inner_ξ18_dOp (d : Fin 18 → ℝ) :
    ⟪ξ18, dOp d ξ18⟫ = (d 0 + d 1 + d 2 + d 3 + d 4 + d 5 + d 6 + d 7 + d 9 + d 10 + d 11 +
      d 12 + d 13 + d 14 + d 15 + d 16) / 16 := by
  rw [inner_dOp]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, ξ18]
  simp
  ring

/-- Lifted diagonals have the same `ξ`-moments as on `ℝ⁹`. -/
theorem inner_ξ18_dOp_lift (d : Fin 9 → ℝ) : ⟪ξ18, dOp (d ∘ base) ξ18⟫ = ⟪ξ₉, dOp d ξ₉⟫ := by
  rw [inner_ξ18_dOp, inner_ξ₉_dOp]
  simp [base]
  ring

theorem norm_ξ18 : ‖ξ18‖ = 1 := by
  have h := inner_ξ18_dOp 1
  rw [dOp_one, one_apply_eq_self, real_inner_self_eq_norm_sq] at h
  simp only [Pi.one_apply] at h
  norm_num at h
  rcases h with h | h
  · exact h
  · linarith [norm_nonneg ξ18]

theorem norm_sq_dOp_ξ18 (d : Fin 18 → ℝ) :
    ‖dOp d ξ18‖ ^ 2 = (d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 + d 3 ^ 2 + d 4 ^ 2 + d 5 ^ 2 + d 6 ^ 2 +
      d 7 ^ 2 + d 9 ^ 2 + d 10 ^ 2 + d 11 ^ 2 + d 12 ^ 2 + d 13 ^ 2 + d 14 ^ 2 + d 15 ^ 2 +
      d 16 ^ 2) / 16 := by
  rw [← real_inner_self_eq_norm_sq, dOp_symm, ← mul_apply_eq_comp, dOp_mul, inner_ξ18_dOp]
  simp only [Pi.mul_apply, sq]

/-- `X = diag(x ∘ base)`, the lift of the `ℝ⁹` edge operator. -/
def unifiedX (c : ℝ) : Q18 →L[ℝ] Q18 := dOp (x9 c ∘ base)

/-- `B_0 = X² - 1/4 = diag(b₀ ∘ base)`. -/
def unifiedB₀ (c : ℝ) : Q18 →L[ℝ] Q18 := dOp (b0d c ∘ base)

/-- The diagonal of `B_1`: the `ℝ⁹` diagonal with the sheet sign. -/
def b1u : Fin 18 → ℝ := fun i => sheet i * b1d (base i)

/-- `B_1 = diag(± b₁ ∘ base)`, odd under the swap. -/
def unifiedB₁ : Q18 →L[ℝ] Q18 := dOp b1u

theorem b1u_swapFun (i : Fin 18) : b1u (swapFun i) = -b1u i := by
  simp only [b1u, sheet_swapFun, base_swapFun, neg_mul]

theorem unifiedX_mul_self (c : ℝ) :
    unifiedX c * unifiedX c = (1 / 4 : ℝ) • 1 + unifiedB₀ c := by
  rw [unifiedX, unifiedB₀, dOp_mul, ← dOp_one, ← dOp_smul, ← dOp_add]
  congr 1
  funext i
  have h := congrFun (x9_mul_self c) (base i)
  simp only [Pi.mul_apply, Pi.add_apply, Pi.div_apply, Pi.ofNat_apply] at h
  simp only [Pi.mul_apply, Function.comp_apply, Pi.add_apply, Pi.smul_apply, Pi.one_apply,
    smul_eq_mul, h]
  ring

theorem inner_ξ18_unifiedB₁ : ⟪ξ18, unifiedB₁ ξ18⟫ = 0 := by
  rw [unifiedB₁, inner_ξ18_dOp]
  simp [b1u, sheet, base]
  ring

/-- The vertex representation `Z(f) = diag(f(x_{base i}))`. -/
def vertexDiag18 (c : ℝ) : VertexAlgebra →ₐ[ℝ] (Q18 →L[ℝ] Q18) :=
  (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 18)).toAlgEquiv.toAlgHom.comp
    ((Matrix.diagonalAlgHom ℝ).comp
      (AlgHom.pi fun i => ContinuousMap.evalAlgHom ℝ ℝ (pt9 c (base i))))

theorem vertexDiag18_apply (c : ℝ) (f : VertexAlgebra) :
    vertexDiag18 c f = dOp fun i => f (pt9 c (base i)) := rfl

theorem vertexDiag18_vertexId {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) :
    vertexDiag18 c vertexId = dOp (pts9 c ∘ base) := by
  rw [vertexDiag18_apply]
  congr 1
  funext i
  exact pt9_val hc0 hc1 (base i)

/-- The unified witness: `markedMeanPhysical c b` doubled along `ℝ⁹ ⊗ ℝ²`, with `X`, `B_0`
and `Z(f)` acting as `T ⊗ 1` and `B_1` as `B_1 ⊗ σ_z`, and `ξ = ξ₉ ⊗ (1, 1)/√2`. -/
def unifiedPhysical (c b : ℝ) : PhysicalSpace where
  G := Q18
  Z := vertexDiag18 c
  Z_symm _ := dOp_symm _
  X := unifiedX c
  B₀ := unifiedB₀ c
  B₁ := unifiedB₁
  b := b
  limit := unifiedX_mul_self c
  ξ := ξ18
  norm_ξ := norm_ξ18
  centered := inner_ξ18_unifiedB₁

end Witness

/-! ## Section 5: the values and the six regressions of the unified witness -/

section UnifiedValues

variable {c : ℝ}

theorem norm_unifiedB₀ (c : ℝ) : ‖unifiedB₀ c‖ = max (Real.sqrt 3 / 8) (3 * c ^ 2 / 4) := by
  refine le_antisymm (norm_dOp_le (le_max_of_le_left (by positivity)) fun i => ?_) ?_
  · rw [← norm_markedMeanB₀]
    exact abs_le_norm_dOp (b0d c) (base i)
  · exact max_le (le_norm_dOp (b0d c ∘ base) 0) (le_norm_dOp (b0d c ∘ base) 8)

theorem inner_ξ18_unifiedB₀ : ⟪ξ18, unifiedB₀ c ξ18⟫ = 0 := by
  rw [unifiedB₀, inner_ξ18_dOp_lift]
  exact inner_ξ₉_markedMeanB₀

theorem inner_ξ18_unifiedX : ⟪ξ18, unifiedX c ξ18⟫ = 0 := by
  rw [unifiedX, inner_ξ18_dOp_lift]
  exact inner_ξ₉_markedMeanX

theorem norm_sq_unifiedB₀_ξ18 : ‖unifiedB₀ c ξ18‖ ^ 2 = 3 / 64 := by
  rw [unifiedB₀, norm_sq_dOp_ξ18]
  simp [b0d, base, varC_sq]
  norm_num

theorem norm_sq_unifiedB₁_ξ18 : ‖unifiedB₁ ξ18‖ ^ 2 = 3 / 64 := by
  rw [unifiedB₁, norm_sq_dOp_ξ18]
  simp [b1u, sheet, b1d, base, varC_sq]
  norm_num

theorem inner_ξ18_vertexId (hc0 : 0 < c) (hc1 : c ≤ 1) :
    ⟪ξ18, vertexDiag18 c vertexId ξ18⟫ = c := by
  rw [vertexDiag18_vertexId hc0 hc1, inner_ξ18_dOp_lift, ← vertexDiag9_vertexId hc0 hc1]
  exact inner_ξ₉_vertexId hc0 hc1 0

theorem three_halves_le_norm_vertexId18 (hc0 : 0 < c) (hc1 : c ≤ 1) :
    3 * c / 2 ≤ ‖vertexDiag18 c vertexId‖ := by
  rw [vertexDiag18_vertexId hc0 hc1]
  exact le_norm_dOp (pts9 c ∘ base) 8

theorem hasMarkedVariance_unifiedPhysical (c b : ℝ) :
    hasMarkedVariance (unifiedPhysical c b) :=
  norm_sq_unifiedB₁_ξ18.ge

theorem hasUnmarkedVariance_unifiedPhysical (c b : ℝ) :
    hasUnmarkedVariance (unifiedPhysical c b) := by
  change Real.sqrt 3 / 8 ≤ ‖unifiedB₀ c‖
  rw [norm_unifiedB₀]
  exact le_max_left _ _

theorem hasMarkedFaceMean_unifiedPhysical (c b : ℝ) :
    hasMarkedFaceMean c (unifiedPhysical c b) := by
  change 3 / 4 * c ^ 2 ≤ ‖unifiedB₀ c‖
  rw [norm_unifiedB₀]
  exact le_max_of_le_right (le_of_eq (by ring))

theorem hasVertexMoment_unifiedPhysical (hc0 : 0 < c) (hc1 : c ≤ 1) (b : ℝ) :
    hasVertexMoment c (unifiedPhysical c b) := by
  change c ≤ ‖vertexDiag18 c vertexId‖
  linarith [three_halves_le_norm_vertexId18 hc0 hc1]

/-- The unified witness (`0 < c ≤ 1`) passes all six regressions, with the exact values
`‖B_0‖ = max (√3/8) (3c²/4)`, `⟪ξ, B_0 ξ⟫ = ⟪ξ, B_1 ξ⟫ = ⟪ξ, X ξ⟫ = 0`,
`‖B_0 ξ‖² = ‖B_1 ξ‖² = 3/64`, `⟪ξ, Z(id) ξ⟫ = c` and `‖Z(id)‖ ≥ 3c/2`. -/
theorem unifiedPhysical_regressions (hc0 : 0 < c) (hc1 : c ≤ 1) (b : ℝ) :
    let S := unifiedPhysical c b
    S.L nullTestWord = 0 ∧
      Real.sqrt (1 + 3 * b ^ 2 / 64) ≤ ‖S.L (markedObstructionWord b)‖ ∧
      Real.sqrt 3 / 8 ≤ ‖S.L unmarkedWord‖ ∧
      max (Real.sqrt 3 / 8) (3 / 4 * c ^ 2) ≤ ‖S.B₀‖ ∧
      S.L markedLetter₁ = (1 - b) • S.L markedLetter₀ + b • S.B₁ ∧
      c ≤ ‖S.Z vertexId‖ ∧ S.Z vertexId ≠ 0 ∧
      ‖S.B₀‖ = max (Real.sqrt 3 / 8) (3 * c ^ 2 / 4) ∧
      ⟪S.ξ, S.Z vertexId S.ξ⟫ = c ∧ 3 * c / 2 ≤ ‖S.Z vertexId‖ ∧
      ⟪S.ξ, S.B₀ S.ξ⟫ = 0 ∧ ‖S.B₀ S.ξ‖ ^ 2 = 3 / 64 ∧
      ⟪S.ξ, S.B₁ S.ξ⟫ = 0 ∧ ‖S.B₁ S.ξ‖ ^ 2 = 3 / 64 ∧ ⟪S.ξ, S.X S.ξ⟫ = 0 := by
  intro S
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := physicalSix_regressions S hc0
    (hasMarkedVariance_unifiedPhysical c b) (hasUnmarkedVariance_unifiedPhysical c b)
    (hasMarkedFaceMean_unifiedPhysical c b) (hasVertexMoment_unifiedPhysical hc0 hc1 b)
  exact ⟨h1, h2, h3, h4, h5, h6, h7, norm_unifiedB₀ c, inner_ξ18_vertexId hc0 hc1,
    three_halves_le_norm_vertexId18 hc0 hc1, inner_ξ18_unifiedB₀, norm_sq_unifiedB₀_ξ18,
    inner_ξ18_unifiedB₁, norm_sq_unifiedB₁_ξ18, inner_ξ18_unifiedX⟩

end UnifiedValues

/-! ## Section 6: the expectation, `A_det`, `S_det` and the source inclusion on the witness -/

section UnifiedExpectation

/-- In every represented algebra, `B_0 = X² - 1/4` is forced into `A_det` once `X` is:
`E(B_0) = X E(X) - 1/4 = B_0`. So `B_0 ∉ A_det` is impossible with `X ∈ A_det`. -/
theorem expectation_B₀_eq_of_fixed_X (S : PhysicalSpace) {𝒜 : Subalgebra ℝ (S.G →L[ℝ] S.G)}
    {ξ : S.G} (C : SubalgDetExpectation (Rows9And11PhysicalVarianceFix.vectorState ξ) 𝒜)
    {Xa Ba : 𝒜} (hX : (Xa : S.G →L[ℝ] S.G) = S.X) (hB : (Ba : S.G →L[ℝ] S.G) = S.B₀)
    (hfix : C.E Xa = Xa) : C.E Ba = Ba := by
  have hBa : Ba = Xa * Xa - (1 / 4 : ℝ) • 1 := Subtype.ext (by
    rw [Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_smul, Subalgebra.coe_one, hX, hB,
      S.limit]
    abel)
  rw [hBa, map_sub, C.left Xa hfix, hfix, map_smul, C.unital]

/-- The swap `J = 1 ⊗ σ_x` as a symmetric involution fixing `ξ`. -/
def unifiedInvolution : SymInvolution ξ18 := ⟨swapJ, swapJ_mul_self, swapJ_symm, swapJ_ξ18⟩

/-- The full algebra of operators on `ℝ¹⁸`, which contains `X`, `B_0`, `B_1`, every `Z(f)`
and every inverse. -/
abbrev unifiedAlg : Subalgebra ℝ (Q18 →L[ℝ] Q18) := ⊤

/-- An operator on `ℝ¹⁸` as an element of `unifiedAlg`. -/
def topEl (T : Q18 →L[ℝ] Q18) : unifiedAlg := ⟨T, Algebra.mem_top⟩

/-- The conditional expectation `E(T) = (T + J T J)/2` onto the commutant of `J`. -/
def unifiedExpectation :
    SubalgDetExpectation (Rows9And11PhysicalVarianceFix.vectorState ξ18) unifiedAlg :=
  unifiedInvolution.expectation unifiedInvolution.stable_top

theorem unifiedExpectation_coe (T : Q18 →L[ℝ] Q18) :
    (unifiedExpectation.E (topEl T) : Q18 →L[ℝ] Q18) = unifiedInvolution.twirl T := rfl

theorem isFixedStar_of_swapInvariant {d : Fin 18 → ℝ} (hd : ∀ i, d (swapFun i) = d i) :
    IsFixedStar unifiedExpectation (topEl (dOp d)) :=
  unifiedInvolution.isFixedStar_of_commute _ (swapJ_commute_dOp hd) (dOp_symm _)

theorem isFixedStar_unifiedX (c : ℝ) : IsFixedStar unifiedExpectation (topEl (unifiedX c)) :=
  isFixedStar_of_swapInvariant (lift_swapFun _)

theorem isFixedStar_unifiedB₀ (c : ℝ) : IsFixedStar unifiedExpectation (topEl (unifiedB₀ c)) :=
  isFixedStar_of_swapInvariant (lift_swapFun _)

theorem isFixedStar_vertexDiag18 (c : ℝ) (f : VertexAlgebra) :
    IsFixedStar unifiedExpectation (topEl (vertexDiag18 c f)) :=
  isFixedStar_of_swapInvariant (d := fun i => f (pt9 c (base i))) fun i => by
    simp only [base_swapFun]

theorem unifiedExpectation_B₁ : unifiedExpectation.E (topEl unifiedB₁) = 0 :=
  unifiedInvolution.expectation_eq_zero_of_anticommute _ (swapJ_anticommute_dOp b1u_swapFun)

theorem unifiedB₁_ne_zero : unifiedB₁ ≠ 0 := fun h => by
  have := norm_sq_unifiedB₁_ξ18
  rw [h, zero_apply, norm_zero] at this
  norm_num at this

/-- Non-triviality: `E(B_1) = 0 ≠ B_1`, so `B_1 ∉ A_det` and `E` is not the identity. -/
theorem unifiedExpectation_B₁_ne : unifiedExpectation.E (topEl unifiedB₁) ≠ topEl unifiedB₁ := by
  rw [unifiedExpectation_B₁]
  intro h
  exact unifiedB₁_ne_zero (congrArg Subtype.val h).symm

theorem not_isFixedStar_unifiedB₁ : ¬ IsFixedStar unifiedExpectation (topEl unifiedB₁) :=
  fun h => unifiedExpectation_B₁_ne h.1

/-- `S_det = closure(A_det ξ)` is the fixed space of `J`: the vectors with equal copies. -/
theorem mem_unifiedSdet_iff (v : Q18) :
    v ∈ fixedCyclicSubspace unifiedExpectation ↔ swapJ v = v :=
  unifiedInvolution.mem_fixedCyclicSubspace_top_iff norm_ξ18 v

/-- The orthogonal projection `(1 + J)/2` onto `S_det`. -/
def detProj : Q18 →L[ℝ] Q18 := (1 / 2 : ℝ) • (1 + swapJ)

theorem detProj_apply (x : Q18) : detProj x = (1 / 2 : ℝ) • (x + swapJ x) := by
  rw [detProj, smul_apply, add_apply, one_apply_eq_self]

theorem swapJ_swapJ (x : Q18) : swapJ (swapJ x) = x := unifiedInvolution.J_J x

theorem swapJ_detProj (x : Q18) : swapJ (detProj x) = detProj x := by
  rw [detProj_apply, map_smul, map_add, swapJ_swapJ, add_comm]

theorem orthoProj_detProj : OrthoProj detProj where
  symm x y := by
    rw [detProj_apply, detProj_apply, real_inner_smul_left, real_inner_smul_right, inner_add_left,
      inner_add_right, swapJ_symm]
  idem x := by
    rw [detProj_apply (detProj x), swapJ_detProj]
    module

/-- The range of `(1 + J)/2` is exactly `S_det`. -/
theorem detProj_mem_unifiedSdet (x : Q18) : detProj x ∈ fixedCyclicSubspace unifiedExpectation :=
  (mem_unifiedSdet_iff _).mpr (swapJ_detProj x)

theorem detProj_eq_self_of_mem {v : Q18} (hv : v ∈ fixedCyclicSubspace unifiedExpectation) :
    detProj v = v := by
  rw [detProj_apply, (mem_unifiedSdet_iff v).mp hv]
  module

/-- The source inclusion `ran P₁ + X ran P₁ ⊆ S_det` for the projection onto `S_det`. -/
theorem unified_source_inclusion_detProj (c : ℝ) (x : Q18) :
    detProj x ∈ fixedCyclicSubspace unifiedExpectation ∧
      unifiedX c (detProj x) ∈ fixedCyclicSubspace unifiedExpectation :=
  source_inclusion_of_fixed unifiedExpectation (isFixedStar_unifiedX c) detProj_mem_unifiedSdet x

/-- The generators `X` and `Z(f)` of the deterministic algebra. -/
def unifiedGenerators (c : ℝ) : Set unifiedAlg :=
  {topEl (unifiedX c)} ∪ Set.range fun f => topEl (vertexDiag18 c f)

theorem isFixedStar_unifiedGenerators (c : ℝ) :
    ∀ a ∈ unifiedGenerators c, IsFixedStar unifiedExpectation a := by
  rintro a (rfl | ⟨f, rfl⟩)
  · exact isFixedStar_unifiedX c
  · exact isFixedStar_vertexDiag18 c f

/-- For every `P₁` ranging in `closure(alg(X, Z(f)) ξ)`, every source row lies in `S_det`. -/
theorem unified_sourceRow_mem_of_generators (c : ℝ) {P₁ : Q18 →L[ℝ] Q18}
    (hP : ∀ x, P₁ x ∈ wordCyclicSubspace (ξ := ξ18) (unifiedGenerators c)) (v : Column 2 Q18) :
    sourceRow (unifiedX c) (diagAct P₁ v) ∈ fixedCyclicSubspace unifiedExpectation :=
  sourceRow_mem_of_generators unifiedExpectation (isFixedStar_unifiedGenerators c)
    (X := topEl (unifiedX c)) (Or.inl rfl) hP v

/-- Target 1 in one statement: on the unified witness (`0 < c ≤ 1`), all six regressions hold;
`E` is a conditional expectation on an algebra containing `X`, `B_0`, `B_1` and every `Z(f)`,
preserving the vector state of `ξ`; `X`, `B_0` and every `Z(f)` lie in `A_det`; `E(B_1) = 0`,
so `B_1 ∉ A_det`; the projection `(1 + J)/2` onto `S_det` and every projection ranging in
`closure(alg(X, Z(f)) ξ)` satisfy `ran P₁ + X ran P₁ ⊆ S_det`. -/
theorem unified_witness {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (b : ℝ) :
    hasMarkedVariance (unifiedPhysical c b) ∧ hasUnmarkedVariance (unifiedPhysical c b) ∧
      hasMarkedFaceMean c (unifiedPhysical c b) ∧ hasVertexMoment c (unifiedPhysical c b) ∧
      IsFixedStar unifiedExpectation (topEl (unifiedX c)) ∧
      IsFixedStar unifiedExpectation (topEl (unifiedB₀ c)) ∧
      (∀ f, IsFixedStar unifiedExpectation (topEl (vertexDiag18 c f))) ∧
      unifiedExpectation.E (topEl unifiedB₁) = 0 ∧
      ¬ IsFixedStar unifiedExpectation (topEl unifiedB₁) ∧
      OrthoProj detProj ∧
      (∀ x, detProj x ∈ fixedCyclicSubspace unifiedExpectation ∧
        unifiedX c (detProj x) ∈ fixedCyclicSubspace unifiedExpectation) ∧
      (∀ P₁ : Q18 →L[ℝ] Q18,
        (∀ x, P₁ x ∈ wordCyclicSubspace (ξ := ξ18) (unifiedGenerators c)) →
        ∀ v, sourceRow (unifiedX c) (diagAct P₁ v) ∈ fixedCyclicSubspace unifiedExpectation) :=
  ⟨hasMarkedVariance_unifiedPhysical c b, hasUnmarkedVariance_unifiedPhysical c b,
    hasMarkedFaceMean_unifiedPhysical c b, hasVertexMoment_unifiedPhysical hc0 hc1 b,
    isFixedStar_unifiedX c, isFixedStar_unifiedB₀ c, isFixedStar_vertexDiag18 c,
    unifiedExpectation_B₁, not_isFixedStar_unifiedB₁, orthoProj_detProj,
    unified_source_inclusion_detProj c, fun _ hP => unified_sourceRow_mem_of_generators c hP⟩

end UnifiedExpectation

/-! ## Section 7: an exact subordination equation on the unified witness -/

section UnifiedSubordination

theorem unifiedInvolution_conj_dOp (d : Fin 18 → ℝ) :
    unifiedInvolution.conj (dOp d) = dOp (d ∘ swapFun) := by
  change swapJ * dOp d * swapJ = _
  rw [swapJ_mul_dOp, mul_assoc, swapJ_mul_self, mul_one]

/-- On diagonals, `E` averages the two copies: `E(diag d) = diag((d + d ∘ swap)/2)`. -/
theorem unifiedExpectation_dOp (d : Fin 18 → ℝ) :
    (unifiedExpectation.E (topEl (dOp d)) : Q18 →L[ℝ] Q18) =
      dOp ((1 / 2 : ℝ) • (d + d ∘ swapFun)) := by
  rw [unifiedExpectation_coe, SymInvolution.twirl, unifiedInvolution_conj_dOp, dOp_smul, dOp_add]

theorem b1u_sq_le (i : Fin 18) : b1u i ^ 2 ≤ 3 / 64 := by
  fin_cases i <;> simp [b1u, sheet, b1d, base, varC_sq] <;> norm_num

theorem one_sub_mul_b1u_ne_zero {t : ℝ} (ht : t ^ 2 < 64 / 3) (i : Fin 18) (s : ℝ)
    (hs : s = 1 ∨ s = -1) : 1 - s * t * b1u i ≠ 0 := by
  have hb := b1u_sq_le i
  have hlt : (t * b1u i) ^ 2 < 1 := by
    rw [mul_pow]
    nlinarith [sq_nonneg t, sq_nonneg (b1u i)]
  intro h
  rcases hs with rfl | rfl <;> nlinarith

/-- The marked resolvent `R_t = (1 - t B_1)⁻¹ = diag(1/(1 - t b₁))`. -/
def markedRes (t : ℝ) : Q18 →L[ℝ] Q18 := dOp fun i => 1 / (1 - t * b1u i)

/-- The self-energy `Σ_t = t² B_1²`. -/
def markedSig (t : ℝ) : Q18 →L[ℝ] Q18 := dOp fun i => t ^ 2 * b1u i ^ 2

/-- The subordinated resolvent `T_t = (1 - t² B_1²)⁻¹`. -/
def markedSub (t : ℝ) : Q18 →L[ℝ] Q18 := dOp fun i => 1 / (1 - t ^ 2 * b1u i ^ 2)

theorem dOp_eq_one {d : Fin 18 → ℝ} (h : ∀ i, d i = 1) : dOp d = 1 := by
  rw [show d = 1 from funext h, dOp_one]

theorem one_sub_dOp (d : Fin 18 → ℝ) : 1 - dOp d = dOp fun i => 1 - d i := by
  rw [← dOp_one, sub_eq_add_neg, ← dOp_neg, ← dOp_add]
  rfl

set_option synthInstance.maxHeartbeats 200000 in
-- The search for `Module ℝ unifiedAlg` through `EuclideanSpace` exceeds the default budget.
/-- The exact subordination equation for the marked perturbation `A = 1 - t B_1` on the unified
witness (`t² < 64/3`): with `D = 1`, `F = t B_1`, `Σ = t² B_1²` and `T = (1 - Σ)⁻¹`,
`(D - F) R = 1`, `T (D - Σ) = 1`, `E(F) = 0`, `E(F R) = Σ E(R)`, hence `E(R) = T`; and
`R ≠ T` for `t ≠ 0`, so the physical resolvent is not itself deterministic. -/
theorem unified_subordination {t : ℝ} (ht : t ^ 2 < 64 / 3) :
    (1 - topEl (t • unifiedB₁)) * topEl (markedRes t) = 1 ∧
      topEl (markedSub t) * (1 - topEl (markedSig t)) = 1 ∧
      unifiedExpectation.E (topEl (t • unifiedB₁)) = 0 ∧
      unifiedExpectation.E (topEl (t • unifiedB₁) * topEl (markedRes t)) =
        topEl (markedSig t) * unifiedExpectation.E (topEl (markedRes t)) ∧
      unifiedExpectation.E (topEl (markedRes t)) = topEl (markedSub t) ∧
      (t ≠ 0 → markedRes t ≠ markedSub t) := by
  have hm (i : Fin 18) := one_sub_mul_b1u_ne_zero ht i 1 (Or.inl rfl)
  have hp (i : Fin 18) := one_sub_mul_b1u_ne_zero ht i (-1) (Or.inr rfl)
  simp only [one_mul, neg_mul, sub_neg_eq_add] at hm hp
  have hq (i : Fin 18) : 1 - t ^ 2 * b1u i ^ 2 ≠ 0 := by
    rw [show 1 - t ^ 2 * b1u i ^ 2 = (1 - t * b1u i) * (1 + t * b1u i) by ring]
    exact mul_ne_zero (hm i) (hp i)
  have hres : (1 - topEl (t • unifiedB₁)) * topEl (markedRes t) = 1 := Subtype.ext (by
    change (1 - t • dOp b1u) * markedRes t = 1
    rw [← dOp_smul, one_sub_dOp, markedRes, dOp_mul]
    refine dOp_eq_one fun i => ?_
    simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hm i])
  have hT : topEl (markedSub t) * (1 - topEl (markedSig t)) = 1 := Subtype.ext (by
    change markedSub t * (1 - markedSig t) = 1
    rw [markedSig, one_sub_dOp, markedSub, dOp_mul]
    refine dOp_eq_one fun i => ?_
    simp only [Pi.mul_apply]
    field_simp [hq i])
  have hF : unifiedExpectation.E (topEl (t • unifiedB₁)) = 0 := by
    rw [show topEl (t • unifiedB₁) = t • topEl unifiedB₁ from rfl, map_smul,
      unifiedExpectation_B₁, smul_zero]
  have hFR : topEl (t • unifiedB₁) * topEl (markedRes t) =
      topEl (dOp fun i => t * b1u i * (1 / (1 - t * b1u i))) := Subtype.ext (by
    change t • dOp b1u * markedRes t = _
    rw [← dOp_smul, markedRes, dOp_mul]
    rfl)
  have hsub : unifiedExpectation.E (topEl (t • unifiedB₁) * topEl (markedRes t)) =
      topEl (markedSig t) * unifiedExpectation.E (topEl (markedRes t)) := by
    rw [hFR]
    refine Subtype.ext ?_
    rw [Subalgebra.coe_mul, unifiedExpectation_dOp, markedRes, unifiedExpectation_dOp]
    change _ = dOp _ * _
    rw [dOp_mul]
    congr 1
    funext i
    simp only [Pi.smul_apply, Pi.add_apply, Pi.mul_apply, Function.comp_apply, b1u_swapFun,
      smul_eq_mul]
    field_simp [hm i, hp i]
    ring
  refine ⟨hres, hT, hF, hsub,
    E_resolvent_eq_of_subordination unifiedExpectation unifiedExpectation.unital hres hT hsub,
    fun ht0 h => ht0 ?_⟩
  have e0 := congrArg (fun T : Q18 →L[ℝ] Q18 => ⟪eB 0, T (eB 0)⟫) h
  have e9 := congrArg (fun T : Q18 →L[ℝ] Q18 => ⟪eB 9, T (eB 9)⟫) h
  simp only [markedRes, markedSub, inner_eB_dOp] at e0 e9
  have h0 : b1u 0 = varC := by simp [b1u, sheet, b1d, base]
  have h9 : b1u 9 = -varC := by simp [b1u, sheet, b1d, base]
  rw [h0, one_div, one_div, inv_inj] at e0
  rw [h9, one_div, one_div, inv_inj] at e9
  have htv : t * varC = 0 := by linear_combination (e9 - e0) / 2
  rcases mul_eq_zero.mp htv with h' | h'
  · exact h'
  · exact absurd h' varC_pos.ne'

end UnifiedSubordination

/-! ## Section 8: Rows 9 and 11 from subordination -/

section Rows

/-- The exact subordination equation implies the one-sided criterion. -/
theorem oneSided_of_subordination_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {𝒜 : Subalgebra ℝ (H →L[ℝ] H)} {ξ : H}
    (C : SubalgDetExpectation (Rows9And11PhysicalVarianceFix.vectorState ξ) 𝒜) {F Sig T R : 𝒜}
    (hsub : C.E (F * R) = Sig * C.E R) (x : H) :
    ⟪x, ((T * (C.E (F * R) - Sig * C.E R) : 𝒜) : H →L[ℝ] H) x⟫ ≤ 0 := by
  rw [hsub, sub_self, mul_zero, ZeroMemClass.coe_zero, zero_apply, inner_zero_right]

/-- Subordination data discharging the inner test with matrix `N` for the first projection
`P₁` and the physical inverse `Ainv`: a represented algebra with a conditional expectation
preserving the vector state of `ξ`; generators of `A_det` containing `X`; `P₁` ranging in
their cyclic subspace; `Ainv` represented by `R = (D - F)⁻¹` with `D ∈ A_det`; a comparison
`T = (D - Σ)⁻¹` (left inverse); the one-sided subordination criterion
`⟪x, T (E(F R) - Σ E(R)) x⟫ ≤ 0` (an equality under the exact equation
`E(F R) = Σ E(R)`); and the inner test for `T`. -/
structure SubordinationInner (S : PhysicalSpace) (P₁ : S.G →L[ℝ] S.G) (Ainv : S.G → S.G)
    (N : Matrix (Fin 2) (Fin 2) ℝ) where
  alg : Subalgebra ℝ (S.G →L[ℝ] S.G)
  E : SubalgDetExpectation (Rows9And11PhysicalVarianceFix.vectorState S.ξ) alg
  W : Set alg
  fixed : ∀ a ∈ W, IsFixedStar E a
  Xa : alg
  Xa_mem : Xa ∈ W
  Xa_coe : (Xa : S.G →L[ℝ] S.G) = S.X
  range : ∀ x, P₁ x ∈ wordCyclicSubspace (ξ := S.ξ) W
  R : alg
  D : alg
  F : alg
  Sig : alg
  T : alg
  represents : ∀ x, Ainv x = (R : S.G →L[ℝ] S.G) x
  fixed_D : E.E D = D
  resolvent : (D - F) * R = 1
  subordinate : T * (D - Sig) = 1
  oneSided : ∀ x, ⟪x, ((T * (E.E (F * R) - Sig * E.E R) : alg) : S.G →L[ℝ] S.G) x⟫ ≤ 0
  innerT : ∀ v, let w := diagAct P₁ v
    ⟪sourceRow S.X w, (T : S.G →L[ℝ] S.G) (sourceRow S.X w)⟫ ≤ ⟪w, matrixLift N w⟫

/-- Subordination data give the inner test for the physical inverse. -/
theorem SubordinationInner.inner {S : PhysicalSpace} {P₁ : S.G →L[ℝ] S.G} {Ainv : S.G → S.G}
    {N : Matrix (Fin 2) (Fin 2) ℝ} (h : SubordinationInner S P₁ Ainv N) :
    ∀ v, let w := diagAct P₁ v
      ⟪sourceRow S.X w, Ainv (sourceRow S.X w)⟫ ≤ ⟪w, matrixLift N w⟫ := by
  have hT := h.innerT
  rw [← h.Xa_coe] at hT ⊢
  exact innerTest_of_subordination_and_generators h.E h.fixed h.Xa_mem h.range h.represents
    h.fixed_D h.resolvent h.subordinate h.oneSided hT

/-- A Row 9 certificate whose inner test is replaced by subordination data. -/
structure Row9SubordinationCertificate (S : PhysicalSpace) where
  P₁ : S.G →L[ℝ] S.G
  P₂ : S.G →L[ℝ] S.G
  Ainv : S.G → S.G
  compression : VertexCompression S.Z P₂ {z | 1 ≤ |(z : ℝ)|} outerRootTrace
  proj₁ : OrthoProj P₁
  proj₂ : OrthoProj P₂
  cover : ∀ x, ⟪x, (1 - P₂) x⟫ ≤ ⟪x, P₁ x⟫
  symm_X : SymOp S.X
  symm_B : SymOp S.B
  pos : PosOp (facePrecision WeightedInverse.weighted S.X S.B)
  inverse : ∀ x, facePrecision WeightedInverse.weighted S.X S.B (Ainv x) = x
  subordination : SubordinationInner S P₁ Ainv WeightedInverse.weighted.M

/-- The Row 9 certificate of subordination data. -/
def Row9SubordinationCertificate.toCertificate {S : PhysicalSpace}
    (C : Row9SubordinationCertificate S) : Row9Certificate S :=
  { C with inner := C.subordination.inner }

/-- A Row 11 certificate whose inner test is replaced by subordination data. -/
structure Row11SubordinationCertificate (S : PhysicalSpace) where
  P₁ : S.G →L[ℝ] S.G
  P₂ : S.G →L[ℝ] S.G
  Ainv : S.G → S.G
  compression : VertexCompression S.Z P₂ Set.univ semicircleTrace
  proj₁ : OrthoProj P₁
  proj₂ : OrthoProj P₂
  cover : ∀ x, ⟪x, (1 - P₂) x⟫ ≤ ⟪x, P₁ x⟫
  symm_X : SymOp S.X
  symm_B : SymOp S.B
  pos : PosOp (facePrecision WeightedInverse.semiweight S.X S.B)
  inverse : ∀ x, facePrecision WeightedInverse.semiweight S.X S.B (Ainv x) = x
  subordination : SubordinationInner S P₁ Ainv WeightedInverse.semiweight.M

/-- The Row 11 certificate of subordination data. -/
def Row11SubordinationCertificate.toCertificate {S : PhysicalSpace}
    (C : Row11SubordinationCertificate S) : Row11Certificate S :=
  { C with inner := C.subordination.inner }

/-- Row 9 input through subordination: `Row9SixRegressionHypothesis` with the inner test of
the certificate replaced by subordination data. The open obligations are the finite-field
moment convergence (`BocaFrameMomentBounds` for every stage), the certificate fields other
than the inner test, and the subordination data of `SubordinationInner`. -/
def Row9SubordinationHypothesis : Prop :=
  ∀ (seq : PrimeCliqueSeq) (ν : ProbabilityMeasure (Fin 5 → ℝ)), StrictMono seq.p →
    Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop
      (𝓝 (65785 / 100000)) →
    Tendsto seq.fiveFaceProb atTop (𝓝 ν) →
    ∃ M : PointedModel, M.Centered ∧ M.LimitRelation ∧
      ∃ (S : PhysicalSpace) (_ : Row9SubordinationCertificate S)
        (T : PhysicalStageComparison S),
        hasMarkedVariance S ∧ hasUnmarkedVariance S ∧
          hasMarkedFaceMean (65785 / 100000) S ∧ hasVertexMoment (65785 / 100000) S ∧
          ∀ n, BocaFrameMomentBounds seq (stageAlphabet n) M 0 S.b (T.L n)

theorem row9SixRegressionHypothesis_of_subordination (h : Row9SubordinationHypothesis) :
    Row9SixRegressionHypothesis := by
  intro seq ν hmono hratio hν
  obtain ⟨M, hc, hl, S, C, T, rest⟩ := h seq ν hmono hratio hν
  exact ⟨M, hc, hl, S, C.toCertificate, T, rest⟩

/-- Row 9 (`0.65785`) from subordination. -/
theorem paleyCliqueConst_lt_65785_of_subordination (h : Row9SubordinationHypothesis) :
    paleyCliqueConst < ((65785 / 100000 : ℝ) : EReal) :=
  paleyCliqueConst_lt_65785_of_six_regressions (row9SixRegressionHypothesis_of_subordination h)

/-- Row 11 input through subordination. The open obligations are the chart word moment bounds,
the certificate fields other than the inner test, and the subordination data. -/
def Row11SubordinationHypothesis : Prop :=
  ∀ (seq : PrimeCliqueSeq) (ν : ProbabilityMeasure (Fin 5 → ℝ)), StrictMono seq.p →
    Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop
      (𝓝 (63299 / 100000)) →
    Tendsto seq.fiveFaceProb atTop (𝓝 ν) →
    ∃ (β₀ : ℝ) (S : PhysicalSpace) (_ : Row11SubordinationCertificate S),
      hasMarkedVariance S ∧ hasUnmarkedVariance S ∧ hasMarkedFaceMean (63299 / 100000) S ∧
        hasVertexMoment (63299 / 100000) S ∧
        CliqueFrameSecondMoment.ChartWordMomentBounds seq S.L β₀ S.b

theorem row11SixRegressionHypothesis_of_subordination (h : Row11SubordinationHypothesis) :
    Row11SixRegressionHypothesis := by
  intro seq ν hmono hratio hν
  obtain ⟨β₀, S, C, rest⟩ := h seq ν hmono hratio hν
  exact ⟨β₀, S, C.toCertificate, rest⟩

/-- Row 11 (`0.63299`) from subordination. -/
theorem paleyCliqueConst_lt_63299_of_subordination (h : Row11SubordinationHypothesis) :
    paleyCliqueConst < ((63299 / 100000 : ℝ) : EReal) :=
  paleyCliqueConst_lt_63299_of_six_regressions (row11SixRegressionHypothesis_of_subordination h)

end Rows

end Paley.FreeProb.Rows9And11ConditionalResolventBridge
