/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.LegendreIrreducibility
public import Paley.Arithmetic.LegendreSymPower
public import Paley.Arithmetic.SL2SymPowerAlg
import all Paley.Arithmetic.LegendreIrreducibility
public import WeilConjectures.EtaleCohomology.Purity.RealSheaves.WeilFundamentalRepresentationDual
public import WeilConjectures.SixFunctors.ProEtale.Adic.LisseMonodromyIrreducible
import WeilConjectures.EtaleCohomology.Purity.RealSheaves.BoundaryStalkInvariantsUnconditional
import WeilConjectures.EtaleCohomology.Purity.RealSheaves.UnramifiedBoundary
import WeilConjectures.EtaleCohomology.Purity.RealSheaves.Chebotarev
import WeilConjectures.WeilSheaf.LissePoincarePairing
import WeilConjectures.WeilSheaf.Bidual
import WeilConjectures.WeilSheaf.FiniteLeray
import WeilConjectures.DeligneLaumon.AffineLine.LocalDuality
import WeilConjectures.WeilSheaf.OpenClosedTriangle
import WeilConjectures.WeilSheaf.TateTwistCohomology
import WeilConjectures.ZetaLinearAlgebra.FrobeniusModule.Exact
import WeilConjectures.WeilSheaf.TraceFunctionVanishing
import WeilConjectures.WeilSheaf.CurveCohomologyWeights
import WeilConjectures.WeilSheaf.UnramifiedBoundaryPurity
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Geometric monodromy of symmetric powers of the Legendre sheaf

Contracting a tensor successively with the two coordinate covectors gives a binary form.
Its value at the first coordinate vector detects a nonzero element of the symmetric summand.
Irreducibility of the space of binary forms then makes the comparison an isomorphism.

For the Legendre family, the first moments over the even extensions exhibit a weight-zero
eigenvalue in compactly supported degree one. Duality rules it out in ordinary degree one,
so localization forces a nonzero boundary stalk where the direct image fails purity.
Inertia there fixes a nonzero vector and acts nontrivially. Its determinant is one by
Chebotarev, so some geometric monodromy operator is a nonidentity unipotent.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

open AlgebraicGeometry CategoryTheory ProEtale Scheme.FiniteEtale

universe u

namespace Paley.Arithmetic.LegendreSymIrred

open LegendreSheaf LegendreSymPower SL2SymPower TameCurveBound

section Matrices

open Matrix

variable {E V Γ : Type*} [Field E] [AddCommGroup V] [Module E V] [Group Γ]
  (ρ : Representation E Γ V) (b : Module.Basis (Fin 2) E V)

/-- Matrices of a two-dimensional representation in a chosen basis. -/
def matrixRep : Γ →* GL (Fin 2) E :=
  (Units.map (LinearMap.toMatrixAlgEquiv b).toMonoidHom).comp ρ.asGroupHom

private lemma matrixRep_irred (hi : ρ.IsIrreducible) :
    IsIrredSubgroup (matrixRep ρ b).range := by
  intro W hw hs
  have h := (Representation.isIrreducible_iff.mp hi).2 (W.comap b.equivFun.toLinearMap)
    fun g v hv ↦ by
      change ⇑(b.repr (ρ g v)) ∈ W
      rw [← LinearMap.toMatrix_mulVec_repr b b]
      rw [← hs _ ⟨g, rfl⟩]
      exact ⟨_, hv, rfl⟩
  rw [Submodule.comap_equiv_eq_map_symm] at h
  have he := b.equivFun.symm.finrank_map_eq W
  have hv : Module.finrank E V = 2 :=
    (Module.finrank_eq_card_basis b).trans (Fintype.card_fin _)
  rcases h with h | h <;> rw [h] at he
  · rw [finrank_bot] at he
    omega
  · rw [finrank_top] at he
    omega

private lemma matrixRep_unipotent {g : Γ} (hne : ρ g ≠ 1) (hsq : (ρ g - 1) ^ 2 = 0) :
    IsNontrivialUnipotent (matrixRep ρ b g) := by
  let e := LinearMap.toMatrixAlgEquiv b
  constructor
  · intro h
    apply hne
    apply e.injective
    rw [map_one]
    exact congrArg Units.val h
  · change (e (ρ g) - 1) ^ 2 = 0
    rw [← map_one e, ← map_sub, ← map_pow, hsq, map_zero]

-- A nonzero intertwiner forces the character to descend to the matrix image.
private lemma intertwiner_eq_zero {E Γ : Type*} [Field E] [CharZero E] [Group Γ]
    (R : Γ →* Matrix.GeneralLinearGroup (Fin 2) E) (hi : IsIrredSubgroup R.range)
    (g : Γ) (hu : IsNontrivialUnipotent (R g)) {j k : ℕ} (hne : j ≠ k)
    (χ : Γ →* Eˣ) (f : HomogSpace E j →ₗ[E] HomogSpace E k)
    (hf : ∀ a v, f (symRep E j (R a) v) = (χ a : E) • symRep E k (R a) (f v)) :
    f = 0 := by
  by_contra h
  obtain ⟨v, hv⟩ : ∃ v, f v ≠ 0 := by
    by_contra! he
    exact h (LinearMap.ext he)
  have hker : R.rangeRestrict.ker ≤ χ.ker := by
    intro a ha
    have ea : R a = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp ha)
    have he := hf a v
    rw [ea, map_one, map_one] at he
    change f v = (χ a : E) • f v at he
    apply MonoidHom.mem_ker.mpr
    apply Units.ext
    exact smul_left_injective E hv (he.symm.trans (one_smul E (f v)).symm)
  obtain ⟨r, hr⟩ := R.rangeRestrict_surjective.hasRightInverse
  let ψ := R.rangeRestrict.liftOfRightInverse r hr ⟨χ, hker⟩
  apply h
  refine symRep_not_iso_twist_of_ne hi ⟨g, rfl⟩ hu hne ψ f ?_
  rintro ⟨_, a, rfl⟩
  apply LinearMap.ext
  intro w
  change f (symRep E j (R a) w) = (ψ (R.rangeRestrict a) : E) • symRep E k (R a) (f w)
  rw [hf, show ψ (R.rangeRestrict a) = χ a from
    MonoidHom.liftOfRightInverse_comp_apply _ _ hr ⟨χ, hker⟩ a]

end Matrices

section Stalk

variable {K : Type u} [Field K] [Finite K] {l : ℕ} [Fact l.Prime] [Fact (ringChar K ≠ l)]
  {Y : Scheme.{u}} [Y.Over (Spec (.of K))] {F : WeilSheaf K l Y} (hF : F.IsLisse)
  (x : Y.finitePoints)

local notation "E" => PadicAlgCl l
local notation "p" => (Y ↘ Spec (CommRingCat.of K))
local notation "s" => Scheme.Hom.geometricFiberPointOfFinitePoint p x
local notation "V" => FrobeniusModule.carrier (F.stalk x)
local notation "D" => FrobeniusModule.carrier (WeilSheaf.stalk (F.dual hF) x)
local notation "T" => F.tensorPow hF

/-- The geometric fundamental group action on a closed stalk. -/
abbrev stalkRep (M : LisseMonodromy l (p).geometricFiber K) :
    Representation E (Aut (fiber s)) V :=
  M.rep s (F.toLisse hF)

private def pairing : D ≃ₗ[E] Module.Dual E V :=
  LinearEquiv.ofBijective
    (WeilCoefficients.dualLinearMap
      (Mod.evaluationPairing (stalkFunctor l s) F.obj.carrier (AdicSheaf.unit l _))
      (asIso (unitSection l s)).symm.toLinearEquiv.toLinearMap)
    (WeilCoefficients.bijective_dualLinearMap
      (IsAdicLisseSheaf.bijective_evaluationPairing hF s)
      (asIso (unitSection l s)).symm.toLinearEquiv)

private def covectors (b : Module.Basis (Fin 2) E V) : Module.Basis (Fin 2) E D :=
  b.dualBasis.map (pairing hF x).symm

variable (M : LisseMonodromy l (Y ↘ Spec (.of K)).geometricFiber K)
  (g : Aut (fiber ((Y ↘ Spec (.of K)).geometricFiberPointOfFinitePoint x)))
  (b : Module.Basis (Fin 2) (PadicAlgCl l) (F.stalk x).carrier)

private lemma pairing_rep (d : D) (v : V) :
    pairing hF x (stalkRep hF.dual x M g d) (stalkRep hF x M g v) = pairing hF x d v := by
  have e := M.mono_evaluationPairing g.asIso (F.toLisse hF) (LisseSheaf.unit l) hF.dual d v
  rw [WeilGroup.mono_hom_app_unit] at e
  exact congrArg (fun z ↦ ((asIso (unitSection l s)).symm.toLinearEquiv z).down) e

local notation "d" => covectors hF x b
local notation "A" => Units.val (matrixRep (stalkRep hF x M) b g)

private lemma pull_covector (i : Fin 2) :
    stalkRep hF.dual x M g⁻¹ (d i) = A i 0 • d 0 + A i 1 • d 1 := by
  apply (pairing hF x).injective
  apply b.ext
  intro j
  have e := pairing_rep hF x M g (stalkRep hF.dual x M g⁻¹ (d i)) (b j)
  rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self] at e
  rw [← e, map_add, map_smul, map_smul]
  simp only [covectors, Module.Basis.map_apply, LinearEquiv.apply_symm_apply,
    LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, Module.Basis.dualBasis_apply_self]
  rw [Module.Basis.dualBasis_apply, ← LinearMap.toMatrixAlgEquiv_apply]
  fin_cases j <;> simp <;> rfl

local notation:max "ev " n:max => homEquiv (tensorStalkEquiv hF x (T n))

private lemma contract_rep (n : ℕ) (v : ((T (n + 1)).stalk x).carrier) (z : D) :
    ev n (stalkRep (F.isLisse_tensorPow hF (n + 1)) x M g v) z =
      stalkRep (F.isLisse_tensorPow hF n) x M g
        (ev n v (stalkRep hF.dual x M g⁻¹ z)) := by
  have h : ∀ w : D, ev n (stalkRep (F.isLisse_tensorPow hF (n + 1)) x M g v)
      (stalkRep hF.dual x M g w) =
        stalkRep (F.isLisse_tensorPow hF n) x M g (ev n v w) :=
    fun w ↦ M.mono_evaluationPairing g.asIso ((F.dual hF).toLisse hF.dual)
      ((T n).toLisse (F.isLisse_tensorPow hF n)) (F.isLisse_tensorPow hF (n + 1)) v w
  specialize h (stalkRep hF.dual x M g⁻¹ z)
  rwa [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self] at h

open MvPolynomial

private def form : ∀ n : ℕ, ((T n).stalk x).carrier →ₗ[E] MvPolynomial (Fin 2) E
  | 0 => (Algebra.linearMap E (MvPolynomial (Fin 2) E)).comp
      (unitCoord x).toLinearMap
  | n + 1 =>
    let f (i : Fin 2) := (form n).comp ((LinearMap.applyₗ (R := E) (d i)).comp
      (ev n).toLinearMap)
    (LinearMap.mulRight E (X 0)).comp (f 0) + (LinearMap.mulRight E (X 1)).comp (f 1)

private lemma form_succ (n : ℕ) (v : ((T (n + 1)).stalk x).carrier) :
    form hF x b (n + 1) v = form hF x b n (ev n v (d 0)) * X 0 +
      form hF x b n (ev n v (d 1)) * X 1 := by
  rw [form]
  rfl

private lemma form_homogeneous (n : ℕ) (v : ((T n).stalk x).carrier) :
    (form hF x b n v).IsHomogeneous n := by
  induction n with
  | zero =>
    rw [form]
    exact isHomogeneous_C _ _
  | succ n ih =>
    rw [form_succ]
    exact ((ih _).mul (isHomogeneous_X E 0)).add ((ih _).mul (isHomogeneous_X E 1))

private lemma form_rep (n : ℕ) (v : ((T n).stalk x).carrier) :
    form hF x b n (stalkRep (F.isLisse_tensorPow hF n) x M g v) =
      linEnd E A (form hF x b n v) := by
  induction n with
  | zero =>
    have ht : stalkRep (F.isLisse_tensorPow hF 0) x M g v = v := by
      exact congrArg (fun f ↦ f.hom v) (WeilGroup.mono_hom_app_unit M g.asIso)
    rw [ht, form]
    exact (AlgHom.commutes (linEnd E A) (unitCoord x v)).symm
  | succ n ih =>
    rw [form_succ, form_succ, contract_rep, contract_rep, ih, ih, pull_covector,
      pull_covector]
    simp only [map_add, map_smul, map_mul, linEnd_X]
    simp only [smul_eq_C_mul]
    ring

private lemma eval_form (n : ℕ) (v : ((T n).stalk x).carrier) :
    eval ![1, 0] (form hF x b n v) = coord hF x n (fun _ ↦ d 0) v := by
  induction n with
  | zero =>
    rw [form, coord]
    exact eval_C (f := ![1, 0]) (unitCoord x v)
  | succ n ih =>
    rw [form_succ, map_add, map_mul, map_mul, eval_X, eval_X]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero]
    rw [ih, coord]
    rfl

variable [LocallyOfFiniteType (Y ↘ Spec (.of K))]

local notation "S" n => WeilSheaf.stalk (symPowerSheaf F hF n) x
local notation:max "ρ " n:max => stalkRep (isLisse_symPowerSheaf hF n) x M

/-- The binary form of a symmetric tensor, in the basis `b`. -/
private def symForm (n : ℕ) : (S n).carrier →ₗ[E] HomogSpace E n :=
  ((form hF x b n).comp (onStalk x (Limits.image.ι (symmetrizer hF n)))).codRestrict
    _ fun _ ↦ form_homogeneous hF x b n _

private theorem symForm_rep (n : ℕ) (v : (S n).carrier) :
    symForm hF x b n (ρ n g v) =
      symRep E n (matrixRep (stalkRep hF x M) b g) (symForm hF x b n v) := by
  let i := Limits.image.ι (symmetrizer hF n)
  let f : (symPowerSheaf F hF n).toLisse (isLisse_symPowerSheaf hF n) ⟶
      (T n).toLisse (F.isLisse_tensorPow hF n) := ObjectProperty.homMk i.hom.hom.f
  have hi : onStalk x i (ρ n g v) =
      stalkRep (F.isLisse_tensorPow hF n) x M g (onStalk x i v) :=
    M.rep_naturality s f g v
  apply Subtype.ext
  change form hF x b n (onStalk x i (ρ n g v)) = linEnd E A (form hF x b n (onStalk x i v))
  rw [hi, form_rep]

private lemma symForm_ne_zero (n : ℕ) : symForm hF x b n ≠ 0 := by
  obtain ⟨v, hv⟩ := (bijective_coord hF x d n).surjective (fun _ ↦ 1)
  have he : coord hF x n (fun _ ↦ d 0) v = 1 := congrFun hv (fun _ ↦ 0)
  let e := symmetrizer hF n
  let w := onStalk x (Limits.factorThruImage e) v
  have hw : onStalk x (Limits.image.ι e) w = onStalk x e v :=
    (WeilSheaf.stalkAtMap_comp _ _
      (Scheme.Hom.geometricFiberPointOfFinitePoint_comp_geometricGaloisFrobenius_pow p x)
      _ _ v).symm.trans (congrArg (fun f ↦ onStalk x f v) (Limits.image.fac e))
  have hone : eval ![1, 0] (symForm hF x b n w).val = 1 := by
    change eval ![1, 0] (form hF x b n (onStalk x (Limits.image.ι e) w)) = 1
    rw [hw, eval_form, coord_symmetrizer]
    simp only [Function.comp_def, he, Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  intro h
  rw [h, LinearMap.zero_apply, Submodule.coe_zero, map_zero] at hone
  exact zero_ne_one hone

variable [IsLocallyNoetherian (Y ↘ Spec (.of K)).geometricFiber]

/-- A unipotent and irreducibility give an equivariant identification with binary forms. -/
theorem exists_symForm_equiv (hM : M.IsEquivalenceAt s)
    (hi : F.IsGeometricallyIrreducible) (hne : stalkRep hF x M g ≠ 1)
    (hsq : (stalkRep hF x M g - 1) ^ 2 = 0) (n : ℕ) :
    ∃ e : (S n).carrier ≃ₗ[E] HomogSpace E n, ∀ a v,
      e (ρ n a v) = symRep E n (matrixRep (stalkRep hF x M) b a) (e v) := by
  let f := symForm hF x b n
  have h := (hM.isIrreducibleAdicLocalSystem_iff (F.toLisse hF)).mp hi
  have hG := matrixRep_irred (stalkRep hF x M) b h
  have hu := matrixRep_unipotent (stalkRep hF x M) b hne hsq
  have hs : LinearMap.range f = ⊤ := by
    refine (symRep_irreducible_of_irred_and_unipotent hG ⟨g, rfl⟩ hu n (LinearMap.range f)
      ?_).resolve_left (mt LinearMap.range_eq_bot.mp (symForm_ne_zero hF x b n))
    rintro _ ⟨a, rfl⟩ _ ⟨_, ⟨v, rfl⟩, rfl⟩
    exact ⟨ρ n a v, symForm_rep hF x M a b n v⟩
  have hr : Module.finrank E V = 2 :=
    (Module.finrank_eq_card_basis b).trans (Fintype.card_fin _)
  have he := (finrank_stalk_symPowerSheaf_two hF x hr n).trans (finrank_homogSpace E n).symm
  have hsur := LinearMap.range_eq_top.mp hs
  have hinj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mpr hsur
  exact ⟨LinearEquiv.ofBijective f ⟨hinj, hsur⟩, fun a ↦ symForm_rep hF x M a b n⟩

/-- A geometrically irreducible rank-two local system with a nonidentity unipotent
in its geometric image has geometrically irreducible symmetric powers in all degrees. -/
theorem isGeometricallyIrreducible_symPowerSheaf_of_unipotent
    (hM : M.IsEquivalenceAt s) (hi : F.IsGeometricallyIrreducible)
    (hr : Module.finrank E V = 2) (hne : stalkRep hF x M g ≠ 1)
    (hsq : (stalkRep hF x M g - 1) ^ 2 = 0) (n : ℕ) :
    (symPowerSheaf F hF n).IsGeometricallyIrreducible := by
  let c := Module.finBasisOfFinrankEq E V hr
  obtain ⟨e, he⟩ := exists_symForm_equiv hF x M g c hM hi hne hsq n
  have h := (hM.isIrreducibleAdicLocalSystem_iff (F.toLisse hF)).mp hi
  have hG := matrixRep_irred (stalkRep hF x M) c h
  have hu := matrixRep_unipotent (stalkRep hF x M) c hne hsq
  apply (hM.isIrreducibleAdicLocalSystem_iff
    ((symPowerSheaf F hF n).toLisse (isLisse_symPowerSheaf hF n))).mpr
  change (ρ n).IsIrreducible
  refine Representation.isIrreducible_iff.mpr ⟨(Module.finrank_pos_iff (R := E)).mp ?_,
    fun W hW ↦ ?_⟩
  · rw [finrank_stalk_symPowerSheaf_two hF x hr]
    omega
  have hs := symRep_irreducible_of_irred_and_unipotent hG ⟨g, rfl⟩ hu n
    (W.map e.toLinearMap) (by
      rintro _ ⟨a, rfl⟩ _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨_, hW a v hv, he a v⟩)
  have hinj := Submodule.map_injective_of_injective (f := e.toLinearMap) e.injective
  rcases hs with hs | hs
  · left
    apply hinj
    rwa [Submodule.map_bot]
  · right
    apply hinj
    rwa [Submodule.map_top, LinearMap.range_eq_top.mpr e.surjective]

end Stalk

section Determinants

open Polynomial

private lemma det_of_frob_conj {E V : Type*} [Field E] [AddCommGroup V] [Module E V]
    [FiniteDimensional E V] (F : FrobeniusModule E) (a : Module.End E V)
    (b : F.carrier ≃ₗ[E] V) (hb : ∀ w, b (F.frobenius w) = a (b w)) :
    LinearMap.det a = LinearMap.det F.frobeniusEnd := by
  have eq : a = b.toLinearMap.comp (F.frobeniusEnd.comp b.symm.toLinearMap) := by
    ext v
    obtain ⟨w, rfl⟩ := b.surjective v
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
    exact (hb w).symm
  rw [eq, LinearMap.det_conj]

private lemma square_zero_of_fixed {E V : Type*} [Field E] [AddCommGroup V] [Module E V]
    [FiniteDimensional E V] (hr : Module.finrank E V = 2) (a : Module.End E V)
    (ha : LinearMap.det a = 1) {v : V} (hv : v ≠ 0) (he : a v = v) : (a - 1) ^ 2 = 0 := by
  let b := Module.finBasisOfFinrankEq E V hr
  have hc : a.charpoly = X ^ 2 - C (LinearMap.trace E V a) * X + 1 := by
    rw [← LinearMap.charpoly_toMatrix _ b, Matrix.charpoly_fin_two,
      ← LinearMap.trace_eq_matrix_trace, LinearMap.det_toMatrix, ha, map_one]
  have h : a.HasEigenvalue 1 :=
    Module.End.hasEigenvalue_of_hasEigenvector (x := v)
      ⟨Module.End.mem_eigenspace_iff.mpr (he.trans (one_smul _ _).symm), hv⟩
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, hc, IsRoot, eval_add, eval_sub,
    eval_pow, eval_mul, eval_X, eval_C, eval_one, one_pow, mul_one] at h
  have ht : LinearMap.trace E V a = 1 + 1 := by linear_combination -h
  have hp : a.charpoly = (X - 1) ^ 2 := by rw [hc, ht, map_add, map_one]; ring
  simpa only [hp, map_pow, map_sub, aeval_X, map_one] using LinearMap.aeval_self_charpoly a

variable {K : Type u} [Field K] [Finite K] {l : ℕ} [Fact l.Prime]
  {U : Scheme.{u}} {q : U ⟶ Spec (.of K)} [IsCurve q]
  [SmoothOfRelativeDimension 1 q] [GeometricallyConnected q]

local notation "E" => PadicAlgCl l

-- The Frobenius elements normally generate a dense subgroup. Restrict to the open
-- kernel of degree before using continuity, which is given on that kernel.
private lemma geometric_det (W : WeilGroup q) {V : Type u} [AddCommGroup V] [Module E V]
    [FiniteDimensional E V] (ρ : Representation E W.carrier V) (hρ : W.IsLisse l ρ)
    (h : ∀ x, LinearMap.det (ρ (W.frobenius x)) = (Nat.card K : E) ^ q.degreeOver x.val)
    (g : W.geometric) : LinearMap.det (ρ g) = 1 := by
  let c : Eˣ := Units.mk0 (Nat.card K : E) (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let χ := (zpowersHom Eˣ c).comp W.deg
  have hsub : Subgroup.normalClosure (Set.range W.frobenius) ≤
      (ρ.detCharacter / χ).ker := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨x, rfl⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker, MonoidHom.div_apply, div_eq_one]
    apply Units.ext
    rw [Representation.coe_detCharacter_apply, h]
    rw [MonoidHom.comp_apply, zpowersHom_apply,
      W.deg_frobenius, toAdd_ofAdd, zpow_natCast, Units.val_pow_eq_pow_val]
    rfl
  have hd := W.dense_frobenius.preimage W.isOpen_ker.isOpenMap_subtypeVal
  have he : (fun a : W.geometric ↦ (ρ.detCharacter a : E)) = fun _ ↦ 1 := by
    refine Continuous.ext_on hd hρ.continuous_det_apply continuous_const fun a ha ↦ ?_
    have hχ := MonoidHom.mem_ker.mp (hsub ha)
    rw [MonoidHom.div_apply, div_eq_one] at hχ
    change (ρ.detCharacter a : E) = 1
    rw [hχ, show χ a = 1 from (congrArg (zpowersHom Eˣ c) (MonoidHom.mem_ker.mp
      a.property)).trans (map_one _)]
    rfl
  exact congrFun he g

end Determinants

section ClosedPoints

variable (K : Type u) [Field K] [Finite K] [Fact (ringChar K ≠ 2)]
  (l : ℕ) [Fact l.Prime] [Fact (ringChar K ≠ l)]

local notation "E" => PadicAlgCl l
local notation "P" => (legendreBase K ↘ Spec (CommRingCat.of K))
local notation "L" => legendreSheaf K l

/-- The determinant at an arbitrary closed parameter, using its own residue degree. -/
theorem det_frob_legendreSheaf_closed (x : (legendreBase K).finitePoints) :
    LinearMap.det (((L).stalk x).frobeniusEnd) = (Nat.card K : E) ^ (P).degreeOver x.val := by
  let n := (P).degreeOver x.val
  have hn : n ≠ 0 := (P).degreeOver_ne_zero x.property
  let k := FiniteField.galoisExtension K n
  let : Finite k := Module.finite_of_finite K
  have : Fact (ringChar k ≠ l) := ⟨by rw [← Algebra.ringChar_eq K k]; exact Fact.out⟩
  have : Fact (ringChar k ≠ 2) := ⟨by rw [← Algebra.ringChar_eq K k]; exact Fact.out⟩
  obtain ⟨y, hy⟩ := (P).exists_fieldPoints_base_eq_of_degreeOver_dvd hn x.property dvd_rfl
  let e := puncturedAffineLinePointsEquiv K (punctures K) k
  let a := (e y).val
  have ha : a ≠ 0 ∧ a ≠ 1 := by simpa [a, punctures] using (e y).property
  have hx : WeilSheaf.finitePointOfFieldPoint (LegendreIrred.point K a ha.1 ha.2) = x := by
    rw [show LegendreIrred.point K a ha.1 ha.2 = y from e.symm_apply_apply y]
    exact Subtype.ext hy
  have hc := LegendreIrred.point_charpoly K l hn a ha.1 ha.2
  dsimp only at hc
  rw [hx, Nat.div_self (Nat.pos_of_ne_zero hn), pow_one] at hc
  have hd := det_frob_legendreSheaf (l := l) a ha.1 ha.2
  rw [LinearMap.det_eq_sign_charpoly_coeff, finrank_stalk_legendreSheaf, hc]
  rw [LinearMap.det_eq_sign_charpoly_coeff, finrank_stalk_legendreSheaf,
    FiniteField.nat_card_galoisExtension K n hn, Nat.cast_pow] at hd
  exact hd

end ClosedPoints

section Weights

open WeilSheaf

variable {K : Type u} [Field K] [Finite K] {l : ℕ} [Fact l.Prime] [Fact (ringChar K ≠ l)]
  {U : Scheme.{u}} [U.Over (Spec (.of K))]
  [IsSeparated (U ↘ Spec (.of K))] [LocallyOfFiniteType (U ↘ Spec (.of K))]
  [QuasiCompact (U ↘ Spec (.of K))] [SmoothOfRelativeDimension 1 (U ↘ Spec (.of K))]
  {F : WeilSheaf K l U} {ι : PadicAlgCl l →+* ℂ}

local notation "E" => PadicAlgCl l

-- Duality pairs this eigenvalue with q / α in compactly supported degree one
-- of the dual. The upper bound there is 1.
private lemma ordinary_not_unit (hF : F.IsLisse) (hw : F.IsPunctuallyPureOfWeight ι 1)
    {α : E} (ha : (F.cohomology 1).frobeniusEnd.HasEigenvalue α) (hn : ‖ι α‖ = 1) :
    False := by
  obtain ⟨e⟩ := nonempty_iso_dual_dual F hF
  have he := (cohomologyEquivOfIso e 1).hasEigenvalue ha
  obtain ⟨B, hB, h⟩ := exists_isPerfPair_compactlySupportedCohomology_dual_mul 1
    (F.dual hF) hF.dual 1 1 (by norm_num)
  have hq : (Nat.card K : E) ^ 1 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, ← Polynomial.mem_roots
    (Polynomial.Monic.ne_zero (LinearMap.charpoly_monic _)),
    LinearMap.charpoly_roots_of_similitude (p := B) hq
      (F := ((F.dual hF).compactlySupportedCohomology 1).frobeniusEnd)
      (G := (((F.dual hF).dual hF.dual).cohomology 1).frobeniusEnd) h] at he
  obtain ⟨β, hb, rfl⟩ := Multiset.mem_map.mp he
  have hβ := (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr
    (Polynomial.isRoot_of_mem_roots hb)
  have hd : (F.dual hF).IsPunctuallyPureOfWeight ι (-1) := fun x ↦ by
    obtain ⟨d⟩ := nonempty_equiv_stalk_dual hF x
    exact (hw x).dual.of_equiv d
  have hle := hasWeightsAtMostOver_compactlySupportedCohomology hd.isMixedOfWeightsAtMost
    1 β hβ
  norm_num at hle
  rw [pow_one, map_div₀, map_natCast, norm_div, Complex.norm_natCast, div_eq_iff
    (norm_ne_zero_iff.mpr ((map_ne_zero ι).mpr
      (FrobeniusModule.ne_zero_of_hasEigenvalue hβ))), one_mul] at hn
  have hq' : (1 : ℝ) < Nat.card K := by exact_mod_cast Finite.one_lt_card
  exact hq'.not_ge (hn.trans_le hle)

variable {C : Scheme.{u}} [C.Over (Spec (.of K))] [IsProper (C ↘ Spec (.of K))]
  [SmoothOfRelativeDimension 1 (C ↘ Spec (.of K))]
  (j : U ⟶ C) [IsOpenImmersion j] [QuasiCompact j] [j.IsOver (Spec (.of K))]

omit [SmoothOfRelativeDimension 1 (U ↘ Spec (.of K))]
  [SmoothOfRelativeDimension 1 (C ↘ Spec (.of K))] in
open WeilComplex in
private lemma ordinary_push (G : WeilComplex K l U) :
    Nonempty ((((derivedLowerStar j).obj G).cohomology 1).Equiv (G.cohomology 1)) := by
  refine ⟨globalSectionsEquivOfIso (ObjectProperty.isoMk _ ?_)⟩
  exact (_root_.DerivedCategory.homologyFunctor _ 1).mapIso
    (((ProEtaleWeilSheaf.rightDerivedLowerStarCompIso K l j (C ↘ Spec (.of K))).app
      G.obj).symm ≪≫ (Functor.rightDerivedFunctorNatIso
        (ProEtaleWeilSheaf.lowerStarCongr K l (comp_over j _))).app G.obj)

open WeilComplex in
private lemma finite_sections {Z : Scheme.{u}} [Z.Over (Spec (.of K))]
    [IsFinite (Z ↘ Spec (.of K))] [IsReduced Z] (G : WeilComplex K l Z) :
    Nonempty ((G.compactlySupportedCohomology 0).Equiv
      ((homologySheaf 0).obj G).globalSections) := by
  let a := (Z ↘ Spec (.of K))
  have := etale_of_isFinite_of_isReduced a
  have := ProEtaleWeilSheaf.preservesFiniteColimits_lowerStar_of_isFinite_of_etale K l Z
  obtain ⟨e⟩ := WeilComplex.nonempty_equiv_compactlySupportedCohomology_cohomology G 0
  let R := ProEtaleWeilSheaf.lowerStar K l a
  refine ⟨e.trans ((globalSectionsEquivOfIso ?_).trans (globalSectionsLowerStarEquiv a _))⟩
  exact ObjectProperty.isoMk _
    ((_root_.DerivedCategory.homologyFunctor _ 0).mapIso
      (R.rightDerivedFunctorIsoMapDerivedCategory.app G.obj) ≪≫
      ((Functor.mapDerivedCategoryHomologyFunctorIso R 0).app G.obj).symm)

open WeilComplex Pretriangulated in
private lemma triangle_eigenvalue {X Y Z : WeilComplex K l (Spec (.of K))}
    (a : X ⟶ Y) (b : Y ⟶ Z) (c : Z ⟶ X⟦(1 : ℤ)⟧)
    (ht : Triangle.mk a b c ∈ distTriang _) {α : E}
    (ha : (X.cohomologyFrobeniusModule 1).frobeniusEnd.HasEigenvalue α) :
    (Z.cohomologyFrobeniusModule 0).frobeniusEnd.HasEigenvalue α ∨
      (Y.cohomologyFrobeniusModule 1).frobeniusEnd.HasEigenvalue α :=
  let T := Triangle.mk a b c
  FrobeniusModule.hasEigenvalue_of_exact
    (cohomologyδ T 0 1 rfl) (cohomologyMap a 1)
    (cohomologyδ_frobenius T 0 1 rfl) (cohomologyMap_frobenius a 1)
    (exact_cohomologyδ_right T 0 1 rfl ht) ha

omit [SmoothOfRelativeDimension 1 (C ↘ Spec (.of K))] [IsProper (C ↘ Spec (.of K))] in
open WeilComplex in
private lemma boundary_weight {Z : Scheme.{u}} [Z.Over (Spec (.of K))]
    [IsFinite (Z ↘ Spec (.of K))] [IsReduced Z] (i : Z ⟶ C) [i.IsOver (Spec (.of K))]
    (G : WeilComplex K l C) {A : WeilSheaf K l C} (e : (homologySheaf 0).obj G ≅ A)
    (hp : A.IsPunctuallyPureOfWeight ι 1) :
    (((WeilComplex.upperStar i).obj G).compactlySupportedCohomology 0).IsPureOfWeightOver
      K ι 1 := by
  obtain ⟨f⟩ := finite_sections ((WeilComplex.upperStar i).obj G)
  let u := homologySheafUpperStarIso i 0 G ≪≫ (WeilSheaf.upperStar i).mapIso e
  exact FrobeniusModule.IsPureOfWeight.of_equiv (f.trans (globalSectionsEquivOfIso u))
    (hp.upperStar i).isPureOfWeightOver_globalSections

-- Apply localization to Rj_* F on a smooth compactification. In degree zero the
-- boundary complex contributes exactly the sections of the ordinary direct image.
open WeilComplex Pretriangulated in
private lemma not_pure_directImage [IsDominant j]
    (hF : F.IsLisse) (hw : F.IsPunctuallyPureOfWeight ι 1)
    {α : E} (ha : (F.compactlySupportedCohomology 1).frobeniusEnd.HasEigenvalue α)
    (hn : ‖ι α‖ = 1) : ¬ ((directImage j).obj F).IsPunctuallyPureOfWeight ι 1 := by
  intro hp
  obtain ⟨Z, _, i, _, _, _, _, hij⟩ :=
    exists_isReduced_isClosedImmersion_range_eq_compl_of_curve (k₀ := K) j
  let G := (derivedLowerStar j).obj (toComplex.obj F)
  obtain ⟨a, b, c, ht⟩ := exists_distTriang_derivedLowerShriek_structure_openClosed j i hij G
  have e := WeilComplex.compactlySupportedCohomologyEquivOfIso
    (upperStarDerivedLowerStarIso j (toComplex.obj F)) 1
  rcases triangle_eigenvalue a b c ht (e.symm.hasEigenvalue ha) with h | h
  · have hh := boundary_weight i G (homologySheafZeroDerivedLowerStarIso j F) hp α h
    have hq : (1 : ℝ) < Nat.card K := by exact_mod_cast Finite.one_lt_card
    exact (Real.one_lt_rpow hq (by norm_num : (0 : ℝ) < 1 / 2)).ne (hn.symm.trans hh)
  · obtain ⟨f⟩ := WeilComplex.nonempty_equiv_compactlySupportedCohomology_cohomology G 1
    obtain ⟨u⟩ := ordinary_push j (toComplex.obj F)
    exact ordinary_not_unit hF hw (u.hasEigenvalue (f.hasEigenvalue h)) hn

end Weights

section Moment

open LegendreIrred

variable (K : Type u) [Field K] [Finite K] [Fact (ringChar K ≠ 2)]
  (l : ℕ) [Fact l.Prime] [Fact (ringChar K ≠ l)]

local notation "L" => legendreSheaf K l

-- The first moment over even extensions exhibits a weight-zero eigenvalue.
private lemma unit_eigenvalue (ι : PadicAlgCl l →+* ℂ) :
    ∃ α, ((L).compactlySupportedCohomology 1).frobeniusEnd.HasEigenvalue α ∧ ‖ι α‖ = 1 := by
  classical
  have := irreducible_base K
  have hi := isGeometricallyIrreducible_legendreSheaf K l
  have hc :=
    NecklaceMC.subsingleton_geometricCoinvariants_of_geometricallyIrreducible_of_two_le_finrank
      hi (finrank_stalk_legendreSheaf K l (minusOne K)).ge
  let M := (L).compactlySupportedCohomology 1
  have hp (m : ℕ) (hm : 0 < m) : powers (squares M) m = powers {1, 1} m := by
    have h := (trace_moments K l m hm).1
    rw [sum_traceFunction_eq_neg_trace_h1 hi.1 hc (by omega), neg_inj] at h
    rw [powers_squares, h]
    simp [powers, one_add_one_eq_two]
  have hm : 1 ∈ squares M := by
    rw [← Multiset.count_pos, count_eq_of_powers hp one_ne_zero]
    simp
  obtain ⟨α, ha, he⟩ := Multiset.mem_map.mp hm
  refine ⟨α, (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr
    (Polynomial.isRoot_of_mem_roots ha), ?_⟩
  rcases sq_eq_one_iff.mp he with h | h <;> simp [h]

end Moment

section Transport

private lemma transport_unipotent {E V W : Type*} [Field E] [AddCommGroup V] [Module E V]
    [AddCommGroup W] [Module E W] (a : Module.End E V) (b : Module.End E W)
    (f : V ≃ₗ[E] W) (hf : ∀ v, f (a v) = b (f v)) (hne : a ≠ 1) (hsq : (a - 1) ^ 2 = 0) :
    b ≠ 1 ∧ (b - 1) ^ 2 = 0 := by
  constructor
  · intro h
    exact hne (LinearMap.ext fun v ↦ f.injective <| by rw [hf, h, one_apply_eq_self,
      one_apply_eq_self])
  · ext w
    obtain ⟨v, rfl⟩ := f.surjective w
    have h := congrArg f (LinearMap.congr_fun hsq v)
    simp only [sq, mul_apply_eq_comp, LinearMap.sub_apply, one_apply_eq_self,
      LinearMap.zero_apply, map_sub, map_zero, hf] at h ⊢
    exact h

variable {l : ℕ} [Fact l.Prime] {Y : Scheme.{u}} [ConnectedSpace Y]
  {K : Type u} [Field K] (M : LisseMonodromy l Y K)
  (F : LisseSheaf l Y) (t s : Spec (.of (AlgebraicClosure K)) ⟶ Y)

private lemma change_stalk (g : Aut (fiber t)) (hne : M.rep t F g ≠ 1)
    (hsq : (M.rep t F g - 1) ^ 2 = 0) :
    ∃ a, M.rep s F a ≠ 1 ∧ (M.rep s F a - 1) ^ 2 = 0 := by
  obtain ⟨π⟩ := PreGaloisCategory.nonempty_iso_of_fiberFunctor (fiber t) (fiber s)
  let f := WeilCoefficients.linearEquivOfIso ((M.mono π).app F)
  let a := Aut.of (π.symm ≪≫ g.asIso ≪≫ π)
  refine ⟨a, transport_unipotent _ _ f (fun v ↦ ?_) hne hsq⟩
  change M.monoLinear π F (M.monoLinear g.asIso F v) =
    M.monoLinear (π.symm ≪≫ g.asIso ≪≫ π) F (M.monoLinear π F v)
  rw [← M.monoLinear_trans, ← M.monoLinear_trans]
  simp

end Transport

section Inertia

open Scheme WeilGroup

variable {K : Type u} [Field K] [Finite K] {l : ℕ} [Fact l.Prime] [Fact (ringChar K ≠ l)]
  {U C : Scheme.{u}} [U.Over (Spec (.of K))] [C.Over (Spec (.of K))]
  (j : U ⟶ C) [IsOpenImmersion j] [QuasiCompact j] [j.IsOver (Spec (.of K))]
  {F : WeilSheaf K l U} {ι : PadicAlgCl l →+* ℂ}

local notation "E" => PadicAlgCl l
local notation "pC" => (C ↘ Spec (CommRingCat.of K))
local notation "q" => (U ↘ Spec (CommRingCat.of K))
local notation "M" => universalLisseMonodromy l (Scheme.Hom.geometricFiber q) K

private lemma impure_point
    [LocallyOfFiniteType (U ↘ Spec (.of K))] [LocallyOfFiniteType (C ↘ Spec (.of K))]
    (hw : F.IsPunctuallyPureOfWeight ι 1)
    (hn : ¬ ((WeilSheaf.directImage j).obj F).IsPunctuallyPureOfWeight ι 1) :
    ∃ y : C.finitePoints, y.val ∉ Set.range j.base ∧
      Nontrivial (((WeilSheaf.lowerStar j).obj F).stalk y).carrier ∧
      ¬ (((WeilSheaf.directImage j).obj F).stalk y).IsPureOfWeight ι
        ((pC).residueCard y.val) 1 := by
  obtain ⟨y, hy⟩ := not_forall.mp hn
  refine ⟨y, ?_, ?_, hy⟩
  · rintro ⟨a, ha⟩
    have h : a ∈ U.finitePoints := by
      rw [← Scheme.Hom.mem_finitePoints_iff_of_isIso j a, ha]
      exact y.property
    exact hy (hw.isPureOfWeight_stalk_directImage j ⟨a, h⟩ y ha)
  · rw [show (WeilSheaf.directImage j : WeilSheaf K l U ⥤ WeilSheaf K l C) =
      WeilSheaf.lowerStar j from rfl] at hy
    by_contra ht
    have := not_nontrivial_iff_subsingleton.mp ht
    apply hy
    intro α ha
    obtain ⟨v, hv⟩ := ha.exists_hasEigenvector
    exact (hv.2 (Subsingleton.elim v 0)).elim

variable
  [IsCurve (U ↘ Spec (.of K))] [IsCurve (C ↘ Spec (.of K))]
  [SmoothOfRelativeDimension 1 (U ↘ Spec (.of K))]
  [SmoothOfRelativeDimension 1 (C ↘ Spec (.of K))]
  [GeometricallyConnected (U ↘ Spec (.of K))] [GeometricallyConnected (C ↘ Spec (.of K))]
  [ConnectedSpace U] [ConnectedSpace C]

-- Use a single choice of base point and equivalence for specialization, the
-- Frobenius determinants, and the test for unramifiedness.
private lemma unipotent_of_impure_boundary [IsRegular (q).geometricFiber]
    [ConnectedSpace (q).geometricFiber]
    (A : ObjectProperty.FullSubcategory (fun F : WeilSheaf K l U ↦ F.IsLisse))
    (hw : A.obj.IsPunctuallyPureOfWeight ι 1) (x : U.finitePoints)
    (hr : Module.finrank E (A.obj.stalk x).carrier = 2)
    (hd : ∀ y, LinearMap.det (A.obj.stalk y).frobeniusEnd =
      (Nat.card K : E) ^ (q).degreeOver y.val)
    (hn : ¬ ((WeilSheaf.directImage j).obj A.obj).IsPunctuallyPureOfWeight ι 1) :
    ∃ g, stalkRep A.property x M g ≠ 1 ∧ (stalkRep A.property x M g - 1) ^ 2 = 0 := by
  have : Smooth pC := SmoothOfRelativeDimension.smooth 1 _
  have : Smooth q := SmoothOfRelativeDimension.smooth 1 _
  have := LocallyOfFiniteType.isLocallyNoetherian pC
  have := IsRegular.of_smooth pC
  have : IsIntegral C := IsRegular.isIntegral C
  obtain ⟨s⟩ := (q).nonempty_algebraicClosure_point
  obtain ⟨GU, _, _⟩ := exists_isFundamentalGroup s
  obtain ⟨GC, _, _⟩ := exists_isFundamentalGroup (s ≫ j)
  let τ := Iso.refl (fiber (s ≫ j))
  let W := ofFundamentalGroup q s GU
  obtain ⟨B₀⟩ := nonempty_basePointData W
  obtain ⟨ξ, hξ⟩ := exists_comp_eq_of_weaklyEtale_of_surjective (UniversalCover.proj B₀.t)
    (UniversalCover.surjective_proj B₀.t) (genericGeomPoint q j)
  let B := BasePointData.ofLift j s GU B₀ ξ hξ
  obtain ⟨e, ho, -, -, -, hf⟩ := exists_equivalence_isLisse_of_lisseMonodromy W l M B
    (universalLisseMonodromy_isEquivalenceAt l _ K B.t)
  let R := e.functor.obj A
  let ρ := R.obj.ρ
  have := R.property.1
  obtain ⟨f, hf⟩ := hf A
  have hr' : Module.finrank E R.obj.V = 2 := (ho A x).choose.finrank_eq.symm.trans hr
  have hd' (g : W.geometric) : LinearMap.det (ρ g) = 1 := by
    refine geometric_det W ρ R.property.2 (fun y ↦ ?_) g
    obtain ⟨b, hb⟩ := ho A y
    exact (det_of_frob_conj (A.obj.stalk y) (ρ (W.frobenius y)) b hb).trans (hd y)
  by_contra hno
  obtain ⟨y, hy, ht, hpt⟩ := impure_point j hw hn
  apply hpt
  let z : ↥((Set.range j.base)ᶜ) := ⟨y.val, hy⟩
  let I := boundaryInertia (p := pC) (pU := q) j s GU z
  obtain ⟨γ, n, hγ, ⟨N⟩⟩ := exists_boundaryNeighbourhood_conj j s GU τ GC z y rfl
  obtain ⟨L, hL, hLr, hLf⟩ :=
    exists_linearMap_stalk_directImage_fundamentalRep_conj j s GU τ GC
      B₀ ξ hξ A.obj A.property z y rfl hγ N
  obtain ⟨u, -⟩ := Representation.exists_linearEquiv_invariants_of_conj ρ _ f hf I
    (⟨_, hγ⟩ : weilGroup q s GU) (boundaryResidueFrobenius j s GU (comp_over j _) τ GC z)
    L hL hLr _ hLf
  -- The nonzero boundary stalk supplies a common fixed vector.
  obtain ⟨v, hv⟩ := exists_ne (0 : (((WeilSheaf.lowerStar j).obj A.obj).stalk y).carrier)
  have hI : ∀ g ∈ I, ∀ w, ρ g w = w := by
    intro g hg
    have hfix : ρ g (u v) = u v := (u v).property ⟨g, hg⟩
    have hv' : (u v : R.obj.V) ≠ 0 := fun he ↦ hv (u.injective
      (by rw [map_zero]; exact Subtype.ext he))
    let a : W.geometric := ⟨g, hg.2⟩
    have hsq := square_zero_of_fixed hr' (ρ g) (hd' a) hv' hfix
    by_cases h : ρ g = 1
    · intro w
      rw [h, one_apply_eq_self]
    have hu := transport_unipotent (ρ a) (fundamentalRep M B.weilMonodromyData A.obj A.property a)
      f (hf a) h hsq
    rw [fundamentalRep_geometric] at hu
    exact (hno (change_stalk M (A.obj.toLisse A.property) B.t _ _ hu.1 hu.2)).elim
  -- Trivial inertia gives purity at z by extension to the larger open curve.
  refine isPureOfWeight_stalk_directImage_of_rep_eq_self j z A.property B.t
    (fun σ hσ w ↦ ?_) hw y rfl
  have hmem : (B.geomEquiv σ : W.carrier) ∈
      weilLocalKernel (p := pC) (pU := q) j s GU z.val := by
    refine ⟨Subgroup.mem_comap.mpr ?_, (B.geomEquiv σ).property⟩
    have he : ((MonoidHom.fst _ _).comp (weilGroup q s GU).subtype)
        (B.geomEquiv σ : W.carrier) = B.geomAut σ :=
      congrArg Prod.fst (B.weilGroupEquiv_geomHom σ)
    rw [he]
    exact BasePointData.geomAut_mem_fixingSubgroup s GU B _ (toBoundaryOpen_comp_over j z.val) hσ
  have hrho := apply_eq_self_of_mem_weilLocalKernel j (comp_over j _) s GU τ GC l
    R.property.2 z hI hmem
  have key := hf (B.geomEquiv σ) (f.symm w)
  erw [hrho (f.symm w)] at key
  rw [LinearEquiv.apply_symm_apply, fundamentalRep_geometric] at key
  erw [ContinuousMulEquiv.symm_apply_apply] at key
  exact key.symm

end Inertia

section Legendre

variable (K : Type u) [Field K] [Finite K] [Fact (ringChar K ≠ 2)]
  (l : ℕ) [Fact l.Prime] [Fact (ringChar K ≠ l)]

local notation "pL" => (legendreBase K ↘ Spec (CommRingCat.of K))
local notation "M" => universalLisseMonodromy l (Scheme.Hom.geometricFiber pL) K
local notation "L" => legendreSheaf K l
local notation "hL" => isLisse_legendreSheaf K l
local notation "E" => PadicAlgCl l

local instance connected_legendre_geometricFiber : ConnectedSpace (pL).geometricFiber := by
  have := LegendreIrred.irreducible_base K
  infer_instance

local instance regular_legendre_geometricFiber : IsRegular (pL).geometricFiber := by
  have : Smooth (pL).geometricFiberToAlgebraicClosure :=
    MorphismProperty.of_isPullback (P := @Smooth) (IsPullback.of_hasPullback _ _)
      (SmoothOfRelativeDimension.smooth 1 pL)
  exact IsRegular.of_smooth (pL).geometricFiberToAlgebraicClosure

/-- A nonidentity unipotent in the geometric monodromy of the Legendre family.
The argument forces ramification at some point of the compactification. -/
theorem exists_unipotent_monodromy_legendreSheaf (x : (legendreBase K).finitePoints) :
    ∃ g, stalkRep hL x M g ≠ 1 ∧ (stalkRep hL x M g - 1) ^ 2 = 0 := by
  have : IsCurve pL :=
    { krullDim_le_one := by
        exact_mod_cast topologicalKrullDim_le_of_smoothOfRelativeDimension pL 1 }
  obtain ⟨c, hc, hs, hg, -, -⟩ := exists_smooth_properCompactification pL
  let : c.Z.Over (Spec (.of K)) := ⟨c.g⟩
  have : c.i.IsOver (Spec (.of K)) := ⟨c.comm.symm⟩
  have : IsCurve (c.Z ↘ Spec (.of K)) := hc
  have : SmoothOfRelativeDimension 1 (c.Z ↘ Spec (.of K)) := hs
  have : GeometricallyConnected (c.Z ↘ Spec (.of K)) := hg
  have : IsProper (c.Z ↘ Spec (.of K)) := c.isProper
  have : ConnectedSpace c.Z := GeometricallyConnected.connectedSpace_of_subsingleton c.g
  have : ConnectedSpace (legendreBase K) := GeometricallyConnected.connectedSpace_of_subsingleton pL
  have := SmoothOfRelativeDimension.smooth 1 c.g
  have := WeilGroup.irreducibleSpace_of_smooth (p := c.g)
  have : IsDominant c.i := ⟨c.i.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
  have : QuasiCompact c.i := by
    have : QuasiCompact (c.i ≫ c.g) := c.comm ▸ inferInstanceAs (QuasiCompact pL)
    exact QuasiCompact.of_comp c.i c.g
  obtain ⟨ι⟩ := PadicAlgCl.nonempty_ringHom_complex l
  obtain ⟨_, ha, hn⟩ := unit_eigenvalue K l ι
  have hw := isPunctuallyPureOfWeight_legendreSheaf K l ι
  exact unipotent_of_impure_boundary c.i ⟨L, hL⟩ hw x (finrank_stalk_legendreSheaf K l x)
    (det_frob_legendreSheaf_closed K l) (not_pure_directImage c.i hL hw ha hn)

omit [Fact (ringChar K ≠ l)] in
private lemma monodromy_equivalence (x : (legendreBase K).finitePoints) :
    (M).IsEquivalenceAt ((pL).geometricFiberPointOfFinitePoint x) := by
  exact universalLisseMonodromy_isEquivalenceAt l _ K _

/-- Every symmetric power of the Legendre local system is geometrically irreducible. -/
theorem isGeometricallyIrreducible_legendreSymPower (k : ℕ) :
    (legendreSymPower K l k).IsGeometricallyIrreducible := by
  let x := LegendreIrred.minusOne K
  obtain ⟨g, hg, hs⟩ := exists_unipotent_monodromy_legendreSheaf K l x
  exact isGeometricallyIrreducible_symPowerSheaf_of_unipotent hL x M g
    (monodromy_equivalence K l x) (LegendreIrred.isGeometricallyIrreducible_legendreSheaf K l)
    (finrank_stalk_legendreSheaf K l x) hg hs k

/-- In positive degree the Legendre symmetric power has zero geometric coinvariants. -/
theorem subsingleton_geometricCoinvariants_legendreSymPower_unconditional (k : ℕ) (hk : 1 ≤ k) :
    Subsingleton ((legendreSymPower K l k).geometricCoinvariants
      (isLisse_legendreSymPower K l k)).carrier :=
  subsingleton_geometricCoinvariants_legendreSymPower K l k hk
    (isGeometricallyIrreducible_legendreSymPower K l k)

local notation:max "σ " n:max " at " x:max => stalkRep (isLisse_legendreSymPower K l n) x M

/-- Even after twisting by an arbitrary geometric character, there are no nonzero
intertwiners between distinct symmetric powers of the Legendre local system. -/
theorem legendreSymPower_intertwiner_eq_zero_of_ne (x : (legendreBase K).finitePoints)
    {j k : ℕ} (hjk : j ≠ k) (χ : Aut (fiber ((pL).geometricFiberPointOfFinitePoint x)) →* Eˣ)
    (f : ((legendreSymPower K l j).stalk x).carrier →ₗ[E]
      ((legendreSymPower K l k).stalk x).carrier)
    (hf : ∀ a v, f (σ j at x a v) = (χ a : E) • σ k at x a (f v)) : f = 0 := by
  obtain ⟨g, hg, hs⟩ := exists_unipotent_monodromy_legendreSheaf K l x
  let b := Module.finBasisOfFinrankEq E ((L).stalk x).carrier (finrank_stalk_legendreSheaf K l x)
  let R := matrixRep (stalkRep hL x M) b
  have hM := monodromy_equivalence K l x
  have hi := LegendreIrred.isGeometricallyIrreducible_legendreSheaf K l
  have h := (hM.isIrreducibleAdicLocalSystem_iff ((L).toLisse hL)).mp hi
  obtain ⟨e, he⟩ := exists_symForm_equiv hL x M g b hM hi hg hs j
  obtain ⟨d, hd⟩ := exists_symForm_equiv hL x M g b hM hi hg hs k
  let t := d.toLinearMap.comp (f.comp e.symm.toLinearMap)
  have hz : t = 0 := by
    refine intertwiner_eq_zero R (matrixRep_irred _ _ h) g
      (matrixRep_unipotent _ _ hg hs) hjk χ t ?_
    intro a w
    obtain ⟨v, rfl⟩ := e.surjective w
    change d (f (e.symm (symRep E j (R a) (e v)))) =
      (χ a : E) • symRep E k (R a) (d (f (e.symm (e v))))
    rw [← he, e.symm_apply_apply, e.symm_apply_apply]
    exact (congrArg d (hf a v)).trans ((map_smul d _ _).trans
      (congrArg ((χ a : E) • ·) (hd a (f v))))
  apply LinearMap.ext
  intro v
  apply d.injective
  have hzero := LinearMap.congr_fun hz (e v)
  change d (f (e.symm (e v))) = 0 at hzero
  erw [e.symm_apply_apply] at hzero
  exact hzero.trans (map_zero d).symm

/-- No rank-one twist identifies two distinct symmetric powers, even on the
geometric fiber. The ranks already distinguish the sheaves. -/
theorem legendreSymPower_not_iso_twist_of_ne {j k : ℕ} (hjk : j ≠ k)
    (T : WeilSheaf K l (legendreBase K)) (hT : T.IsLisse)
    (hr : ∀ x, Module.finrank E (T.stalk x).carrier = 1) :
    ¬ Nonempty ((legendreSymPower K l j).obj.carrier ≅
      (T.tensorObj (legendreSymPower K l k) hT).obj.carrier) := by
  rintro ⟨e⟩
  let x := LegendreIrred.minusOne K
  let s := (pL).geometricFiberPointOfFinitePoint x
  have h : Module.finrank E ((legendreSymPower K l j).stalk x).carrier =
      Module.finrank E ((T.tensorObj (legendreSymPower K l k) hT).stalk x).carrier :=
    (WeilCoefficients.linearEquivOfIso ((geometricStalkFunctor l s).mapIso e)).finrank_eq
  rw [finrank_stalk_legendreSymPower, KatzMC.finrank_stalk_tensorObj, hr, one_mul,
    finrank_stalk_legendreSymPower] at h
  omega

/-- The same obstruction for isomorphisms of Weil sheaves. -/
theorem legendreSymPower_not_iso_weilTwist_of_ne {j k : ℕ} (hjk : j ≠ k)
    (T : WeilSheaf K l (legendreBase K)) (hT : T.IsLisse)
    (hr : ∀ x, Module.finrank E (T.stalk x).carrier = 1) :
    ¬ Nonempty (legendreSymPower K l j ≅ T.tensorObj (legendreSymPower K l k) hT) := by
  rintro ⟨e⟩
  exact legendreSymPower_not_iso_twist_of_ne K l hjk T hT hr
    ⟨(WeilSheaf.carrierFunctor K l _).mapIso e⟩

end Legendre

open Polynomial.Chebyshev in
/-- The Euler characteristic alone gives the Chebyshev sum bound in positive degree. -/
theorem norm_sum_legendreV_of_eulerChar_symPower
    {K : Type u} [Field K] [Fintype K] [DecidableEq K] [Fact (ringChar K ≠ 2)]
    {l : ℕ} [Fact l.Prime] [Fact (ringChar K ≠ l)] (k : ℕ) (hk : 1 ≤ k)
    (he : compactlySupportedEulerChar (legendreSymPower K l k) = -(k + 1 : ℤ)) :
    |∑ a ∈ (Finset.univ.erase (0 : K)).erase 1, (U ℝ k).eval (legendreV K a / 2)| ≤
      (k + 1 : ℝ) * Real.sqrt (Fintype.card K) := by
  have hc := subsingleton_geometricCoinvariants_legendreSymPower_unconditional K l k hk
  have h := isLisse_legendreSymPower K l k
  have := subsingleton_compactlySupportedCohomology_two_of_subsingleton_coinvariants h hc
  rw [compactlySupportedEulerChar_curve h, Module.finrank_zero_of_subsingleton] at he
  exact norm_sum_legendreV_of_symPower_cohomology k hc (by omega)

end Paley.Arithmetic.LegendreSymIrred
