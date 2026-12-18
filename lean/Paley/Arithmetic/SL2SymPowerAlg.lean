/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Algebra.Module.Submodule.Map
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Polynomial.Chebyshev

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Symmetric-power representation theory of `GL₂` in characteristic zero

This module develops the concrete characteristic-zero representation theory of `GL₂(E)` on the
symmetric powers `Sym^k(E²)` using pure linear algebra and homogeneous bivariate polynomials,
without algebraic-group machinery.

1. **Concrete symmetric powers (`ConcreteSymPower`)**: identifies `Sym^k(E²)` with the
 `(k + 1)`-dimensional space `HomogSpace E k` of degree-`k` homogeneous polynomials in
 `MvPolynomial (Fin 2) E`, constructs the monomial basis equivalence `symBasisEquiv E k`,
 the multiplicative monoid action `symEnd E k`, the concrete matrix `symMat E k`, and the
 group representation `symRep E k : GL (Fin 2) E →* (HomogSpace E k ≃ₗ[E] HomogSpace E k)`.
2. **Unipotent Jordan-block classification (`UnipotentFlag`)**: over a field `E` of characteristic
 zero, classifies every nonzero invariant subspace of `stdUnip α = !![1, α; 0, 1]` (`α ≠ 0`) as
 one of the standard flag subspaces `flagSubspace E k m` (`0 ≤ m ≤ k`), and proves that every
 nonzero proper invariant subspace contains `X₀^k` and has vanishing `X₁^k`-coefficient.
3. **Unipotent-irreducibility criterion (`UnipotentIrreducibility`)**: proves that any subgroup
 `G ≤ GL₂(E)` acting irreducibly on `E²` and containing a nontrivial unipotent element acts
 irreducibly on `HomogSpace E k` for every `k : ℕ`, along with character-twist irreducibility,
 vanishing of `G`-invariants for `k ≥ 1`, and Schur-lemma non-isomorphism corollaries.
4. **Traces and Clebsch–Gordan (`TraceChebyshev`)**: establishes the diagonal and conjugate trace
 formulas, identifies the trace with the Chebyshev polynomial of the second kind `U_k`, and
 proves the Clebsch–Gordan trace identity for diagonalizable matrices.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.Arithmetic.SL2SymPower

open Matrix

/-! ## Section 1: Concrete symmetric-power representation on homogeneous polynomials -/

section ConcreteSymPower

/-- The concrete coordinate space `Fin (k + 1) → E` modeling `Sym^k(E²)`. -/
abbrev SymSpace (E : Type*) (k : ℕ) := Fin (k + 1) → E

/-- The space of homogeneous bivariate polynomials of degree `k` over `E`. -/
abbrev HomogSpace (E : Type*) [Field E] (k : ℕ) : Type _ :=
  MvPolynomial.homogeneousSubmodule (Fin 2) E k

/-- The multi-index `(k - j, j) : Fin 2 →₀ ℕ` of the `j`-th basis monomial `X₀^{k - j} X₁^j`. -/
def symExp (k : ℕ) (j : Fin (k + 1)) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 (k - j.val) + Finsupp.single 1 j.val

@[simp]
theorem symExp_apply_zero (k : ℕ) (j : Fin (k + 1)) : symExp k j 0 = k - j.val := by
  simp [symExp]

@[simp]
theorem symExp_apply_one (k : ℕ) (j : Fin (k + 1)) : symExp k j 1 = j.val := by
  simp [symExp]

/-- Different basis indices produce different monomial exponents. -/
theorem symExp_injective (k : ℕ) : Function.Injective (symExp k) := by
  intro i j hij
  apply Fin.ext
  have h1 := congrArg (fun d : Fin 2 →₀ ℕ => d 1) hij
  simpa using h1

/-- The last basis exponent is `(0, k) = Finsupp.single 1 k`. -/
@[simp]
theorem symExp_last (k : ℕ) : symExp k (Fin.last k) = Finsupp.single 1 k := by
  ext i
  fin_cases i <;> simp [symExp]

/-- The `0`-th basis exponent is `(k, 0) = Finsupp.single 0 k`. -/
@[simp]
theorem symExp_zero (k : ℕ) :
    symExp k ⟨0, Nat.zero_lt_succ k⟩ = Finsupp.single 0 k := by
  ext i
  fin_cases i <;> simp [symExp]

private lemma mvCoeff_sub {E : Type*} [Field E] (p q : MvPolynomial (Fin 2) E)
    (d : Fin 2 →₀ ℕ) : (p - q).coeff d = p.coeff d - q.coeff d :=
  map_sub (MvPolynomial.lcoeff E d) p q

private lemma mvCoeff_smul {E : Type*} [Field E] (c : E) (p : MvPolynomial (Fin 2) E)
    (d : Fin 2 →₀ ℕ) : (c • p).coeff d = c * p.coeff d :=
  map_smul (MvPolynomial.lcoeff E d) c p

private lemma finTwo_degree_eq (d : Fin 2 →₀ ℕ) : d.degree = d 0 + d 1 := by
  rw [Finsupp.degree_apply,
    Finset.sum_subset (Finset.subset_univ d.support)
      (fun i _ hi => Finsupp.notMem_support_iff.mp hi),
    Fin.sum_univ_two]

private lemma symExp_degree (k : ℕ) (j : Fin (k + 1)) : (symExp k j).degree = k := by
  rw [finTwo_degree_eq, symExp_apply_zero, symExp_apply_one]
  omega

/-- The `j`-th standard monomial `X₀^{k - j} X₁^j` in `MvPolynomial (Fin 2) E`. -/
def symMonomialPoly (E : Type*) [CommSemiring E] (k : ℕ) (j : Fin (k + 1)) :
    MvPolynomial (Fin 2) E :=
  MvPolynomial.X 0 ^ (k - j.val) * MvPolynomial.X 1 ^ j.val

/-- The polynomial `symMonomialPoly E k j` equals `MvPolynomial.monomial (symExp k j) 1`. -/
theorem symMonomialPoly_eq_monomial (E : Type*) [CommSemiring E] (k : ℕ) (j : Fin (k + 1)) :
    symMonomialPoly E k j = MvPolynomial.monomial (symExp k j) 1 := by
  rw [symMonomialPoly, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul_monomial, mul_one, symExp]

/-- The `j`-th standard basis vector `X₀^{k - j} X₁^j` in `HomogSpace E k`. -/
def symMonomial (E : Type*) [Field E] (k : ℕ) (j : Fin (k + 1)) : HomogSpace E k :=
  ⟨symMonomialPoly E k j, by
    simpa [symMonomialPoly, Nat.sub_add_cancel (Nat.le_of_lt_succ j.isLt)] using
      (MvPolynomial.isHomogeneous_X_pow (R := E) (0 : Fin 2) (k - j.val)).mul
        (MvPolynomial.isHomogeneous_X_pow (R := E) (1 : Fin 2) j.val)⟩

@[simp]
theorem symMonomial_val {E : Type*} [Field E] (k : ℕ) (j : Fin (k + 1)) :
    (symMonomial E k j : MvPolynomial (Fin 2) E) = symMonomialPoly E k j :=
  rfl

/-- Coefficient of `symExp k i` in `symMonomial E k j` is the Kronecker delta. -/
theorem coeff_symMonomial {E : Type*} [Field E] (k : ℕ) (i j : Fin (k + 1)) :
    (symMonomial E k j).val.coeff (symExp k i) = if j = i then 1 else 0 := by
  simp only [symMonomial_val, symMonomialPoly_eq_monomial, MvPolynomial.coeff_monomial,
    (symExp_injective k).eq_iff]

/-- Every degree-`k` homogeneous polynomial expands uniquely in the monomials
`symMonomial E k j`. -/
theorem homogSpace_eq_sum_symMonomial {E : Type*} [Field E] {k : ℕ} (p : HomogSpace E k) :
    p = ∑ j : Fin (k + 1), p.val.coeff (symExp k j) • symMonomial E k j := by
  apply Subtype.ext
  ext d
  simp only [Submodule.coe_sum, SetLike.val_smul, MvPolynomial.coeff_sum,
    symMonomial_val, symMonomialPoly_eq_monomial]
  have hterm : ∀ j : Fin (k + 1),
      (p.val.coeff (symExp k j) • MvPolynomial.monomial (symExp k j) (1 : E)).coeff d =
        if symExp k j = d then p.val.coeff (symExp k j) else 0 := by
    intro j
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one, MvPolynomial.coeff_monomial]
  simp_rw [hterm]
  by_cases hd : d.degree = k
  · have hdsum : d 0 + d 1 = k := by rwa [← finTwo_degree_eq]
    let i : Fin (k + 1) := ⟨d 1, by omega⟩
    have hdi : symExp k i = d := by
      ext r
      fin_cases r
      · change symExp k i 0 = d 0
        rw [symExp_apply_zero]
        have hi : i.val = d 1 := rfl
        omega
      · simp [i]
    rw [Finset.sum_eq_single i]
    · simp [hdi]
    · intro j _ hji
      have hne : symExp k j ≠ d := by
        intro h
        exact hji (symExp_injective k (h.trans hdi.symm))
      simp [hne]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  · rw [p.property.coeff_eq_zero hd]
    symm
    apply Finset.sum_eq_zero
    intro j _
    have hne : symExp k j ≠ d := by
      intro h
      exact hd (h ▸ symExp_degree k j)
    simp [hne]

/-- The explicit linear equivalence `SymSpace E k ≃ₗ[E] HomogSpace E k` sending coordinates `c`
to `∑ j, c j • X₀^{k - j} X₁^j`. -/
def symBasisEquiv (E : Type*) [Field E] (k : ℕ) : SymSpace E k ≃ₗ[E] HomogSpace E k where
  toFun c := ∑ j : Fin (k + 1), c j • symMonomial E k j
  invFun p j := p.val.coeff (symExp k j)
  map_add' c₁ c₂ := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' a c := by
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, mul_smul]
  left_inv c := by
    ext i
    simp only [Submodule.coe_sum, SetLike.val_smul, MvPolynomial.coeff_sum,
      symMonomial_val, symMonomialPoly_eq_monomial, MvPolynomial.smul_monomial, smul_eq_mul,
      mul_one, MvPolynomial.coeff_monomial, (symExp_injective k).eq_iff, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  right_inv p := (homogSpace_eq_sum_symMonomial p).symm

/-- The standard monomial basis `{X₀^{k - j} X₁^j}` of `HomogSpace E k`. -/
def symBasis (E : Type*) [Field E] (k : ℕ) : Module.Basis (Fin (k + 1)) E (HomogSpace E k) :=
  (Pi.basisFun E (Fin (k + 1))).map (symBasisEquiv E k)

@[simp]
theorem symBasis_apply {E : Type*} [Field E] (k : ℕ) (j : Fin (k + 1)) :
    symBasis E k j = symMonomial E k j := by
  simp [symBasis, symBasisEquiv, Pi.single_apply]

@[simp]
theorem symBasis_repr_apply {E : Type*} [Field E] (k : ℕ) (p : HomogSpace E k)
    (j : Fin (k + 1)) :
    (symBasis E k).repr p j = p.val.coeff (symExp k j) := by
  simp [symBasis, symBasisEquiv]

/-- `HomogSpace E k` is finite-dimensional over `E`. -/
instance instFiniteHomogSpace (E : Type*) [Field E] (k : ℕ) :
    Module.Finite E (HomogSpace E k) :=
  Module.Finite.of_basis (symBasis E k)

/-- The dimension of `HomogSpace E k` over `E` is `k + 1`. -/
theorem finrank_homogSpace (E : Type*) [Field E] (k : ℕ) :
    Module.finrank E (HomogSpace E k) = k + 1 := by
  rw [Module.finrank_eq_card_basis (symBasis E k), Fintype.card_fin]

/-- The `E`-algebra endomorphism of `E[X₀, X₁]` induced by a `2 × 2` matrix `g`,
sending `X₀ ↦ g 0 0 • X₀ + g 1 0 • X₁` and `X₁ ↦ g 0 1 • X₀ + g 1 1 • X₁`. -/
def linEnd (E : Type*) [Field E] (g : Matrix (Fin 2) (Fin 2) E) :
    MvPolynomial (Fin 2) E →ₐ[E] MvPolynomial (Fin 2) E :=
  MvPolynomial.aeval fun j : Fin 2 =>
    g 0 j • MvPolynomial.X 0 + g 1 j • MvPolynomial.X 1

@[simp]
theorem linEnd_X {E : Type*} [Field E] (g : Matrix (Fin 2) (Fin 2) E) (j : Fin 2) :
    linEnd E g (MvPolynomial.X j) =
      g 0 j • MvPolynomial.X 0 + g 1 j • MvPolynomial.X 1 := by
  simp [linEnd]

/-- The identity matrix acts as the identity algebra endomorphism. -/
@[simp]
theorem linEnd_one (E : Type*) [Field E] :
    linEnd E (1 : Matrix (Fin 2) (Fin 2) E) = AlgHom.id E (MvPolynomial (Fin 2) E) := by
  ext j
  fin_cases j <;> simp [linEnd]

/-- Matrix multiplication corresponds to composition of linear substitutions. -/
theorem linEnd_mul {E : Type*} [Field E] (g h : Matrix (Fin 2) (Fin 2) E) :
    linEnd E (g * h) = (linEnd E g).comp (linEnd E h) := by
  apply MvPolynomial.algHom_ext
  intro j
  simp only [AlgHom.comp_apply, linEnd_X, map_add, map_smul]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, MvPolynomial.smul_eq_C_mul, MvPolynomial.C_add,
    MvPolynomial.C_mul]
  ring

/-- Linear substitution preserves homogeneous degree `k`. -/
theorem linEnd_isHomogeneous {E : Type*} [Field E] (g : Matrix (Fin 2) (Fin 2) E)
    {p : MvPolynomial (Fin 2) E} {k : ℕ} (hp : p.IsHomogeneous k) :
    (linEnd E g p).IsHomogeneous k := by
  have h1 : ∀ j : Fin 2,
      MvPolynomial.IsHomogeneous
        (g 0 j • (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) E) +
          g 1 j • (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) E)) 1 := by
    intro j
    rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul]
    exact (MvPolynomial.isHomogeneous_C_mul_X (g 0 j) 0).add
      (MvPolynomial.isHomogeneous_C_mul_X (g 1 j) 1)
  simpa [linEnd, one_mul] using hp.aeval _ h1

/-- Linear map on `HomogSpace E k` induced by `linEnd E g`. -/
def symEndFun (E : Type*) [Field E] (k : ℕ) (g : Matrix (Fin 2) (Fin 2) E) :
    HomogSpace E k →ₗ[E] HomogSpace E k where
  toFun p := ⟨linEnd E g p.val, linEnd_isHomogeneous g p.property⟩
  map_add' p q := Subtype.ext (map_add (linEnd E g) p.val q.val)
  map_smul' c p := Subtype.ext (map_smul (linEnd E g) c p.val)

/-- The `k`-th symmetric-power action as a multiplicative monoid homomorphism
`Matrix (Fin 2) (Fin 2) E →* (HomogSpace E k →ₗ[E] HomogSpace E k)`. -/
def symEnd (E : Type*) [Field E] (k : ℕ) :
    Matrix (Fin 2) (Fin 2) E →* (HomogSpace E k →ₗ[E] HomogSpace E k) where
  toFun := symEndFun E k
  map_one' := LinearMap.ext fun p => Subtype.ext (by simp [symEndFun, linEnd_one])
  map_mul' g h := LinearMap.ext fun p => Subtype.ext (by
    simp [symEndFun, linEnd_mul, Module.End.mul_eq_comp])

@[simp]
theorem symEnd_apply_val {E : Type*} [Field E] (k : ℕ) (g : Matrix (Fin 2) (Fin 2) E)
    (p : HomogSpace E k) :
    (symEnd E k g p : MvPolynomial (Fin 2) E) = linEnd E g p.val :=
  rfl

/-- Explicit formula for the action of `symEnd E k g` on a monomial basis element. -/
theorem symEnd_symMonomial {E : Type*} [Field E] (k : ℕ) (g : Matrix (Fin 2) (Fin 2) E)
    (j : Fin (k + 1)) :
    (symEnd E k g (symMonomial E k j) : MvPolynomial (Fin 2) E) =
      (g 0 0 • MvPolynomial.X 0 + g 1 0 • MvPolynomial.X 1) ^ (k - j.val) *
        (g 0 1 • MvPolynomial.X 0 + g 1 1 • MvPolynomial.X 1) ^ j.val := by
  simp [symEnd_apply_val, symMonomial_val, symMonomialPoly]

/-- The `k`-th symmetric-power linear operator transported to `SymSpace E k = Fin (k + 1) → E`. -/
def symAction (E : Type*) [Field E] (k : ℕ) (g : Matrix (Fin 2) (Fin 2) E) :
    SymSpace E k →ₗ[E] SymSpace E k :=
  (symBasisEquiv E k).symm.toLinearMap ∘ₗ symEnd E k g ∘ₗ (symBasisEquiv E k).toLinearMap

/-- The `(k + 1) × (k + 1)` matrix of `symEnd E k g` in the standard monomial basis. -/
def symMat (E : Type*) [Field E] (k : ℕ) (g : Matrix (Fin 2) (Fin 2) E) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) E :=
  LinearMap.toMatrix (symBasis E k) (symBasis E k) (symEnd E k g)

/-- The symmetric-power matrix of the identity is the identity matrix. -/
@[simp]
theorem symMat_one (E : Type*) [Field E] (k : ℕ) :
    symMat E k (1 : Matrix (Fin 2) (Fin 2) E) = 1 := by
  simp [symMat, LinearMap.toMatrix_one]

/-- The symmetric-power matrix is multiplicative. -/
theorem symMat_mul {E : Type*} [Field E] (k : ℕ) (g h : Matrix (Fin 2) (Fin 2) E) :
    symMat E k (g * h) = symMat E k g * symMat E k h := by
  rw [symMat, map_mul, LinearMap.toMatrix_mul]
  rfl

/-- The `k`-th symmetric-power group representation
`symRep E k : GL (Fin 2) E →* (HomogSpace E k ≃ₗ[E] HomogSpace E k)`. -/
def symRep (E : Type*) [Field E] (k : ℕ) :
    GL (Fin 2) E →* (HomogSpace E k ≃ₗ[E] HomogSpace E k) where
  toFun g :=
    { symEnd E k (g : Matrix (Fin 2) (Fin 2) E) with
      invFun := symEnd E k ((g⁻¹ : GL (Fin 2) E) : Matrix (Fin 2) (Fin 2) E)
      left_inv := fun p => by
        have h := LinearMap.congr_fun
          (map_mul (symEnd E k) ((g⁻¹ : GL (Fin 2) E) : Matrix (Fin 2) (Fin 2) E)
            (g : Matrix (Fin 2) (Fin 2) E)).symm p
        simpa [← Units.val_mul] using h
      right_inv := fun p => by
        have h := LinearMap.congr_fun
          (map_mul (symEnd E k) (g : Matrix (Fin 2) (Fin 2) E)
            ((g⁻¹ : GL (Fin 2) E) : Matrix (Fin 2) (Fin 2) E)).symm p
        simpa [← Units.val_mul] using h }
  map_one' := LinearEquiv.ext fun p => by
    change symEnd E k (1 : Matrix (Fin 2) (Fin 2) E) p = p
    simp
  map_mul' g h := LinearEquiv.ext fun p => by
    change symEnd E k ((g * h : GL (Fin 2) E) : Matrix (Fin 2) (Fin 2) E) p =
      symEnd E k (g : Matrix (Fin 2) (Fin 2) E)
        (symEnd E k (h : Matrix (Fin 2) (Fin 2) E) p)
    rw [Units.val_mul, map_mul]
    rfl

@[simp]
theorem symRep_toLinearMap {E : Type*} [Field E] (k : ℕ) (g : GL (Fin 2) E) :
    (symRep E k g : HomogSpace E k →ₗ[E] HomogSpace E k) =
      symEnd E k (g : Matrix (Fin 2) (Fin 2) E) :=
  rfl

@[simp]
theorem symRep_one (E : Type*) [Field E] (k : ℕ) :
    symRep E k 1 = 1 :=
  map_one (symRep E k)

theorem symRep_mul {E : Type*} [Field E] (k : ℕ) (g h : GL (Fin 2) E) :
    symRep E k (g * h) = symRep E k g * symRep E k h :=
  map_mul (symRep E k) g h

@[simp]
theorem symRep_apply_val {E : Type*} [Field E] (k : ℕ) (g : GL (Fin 2) E)
    (p : HomogSpace E k) :
    (symRep E k g p : MvPolynomial (Fin 2) E) =
      linEnd E (g : Matrix (Fin 2) (Fin 2) E) p.val :=
  rfl

end ConcreteSymPower

/-! ## Section 2: Unipotent Jordan-block invariant subspace classification -/

section UnipotentFlag

/-- The standard upper-triangular unipotent matrix `!![1, α; 0, 1]`. -/
def stdUnip {E : Type*} [CommRing E] (α : E) : Matrix (Fin 2) (Fin 2) E :=
  !![1, α; 0, 1]

/-- The standard unipotent matrix `!![1, α; 0, 1]` as an element of `GL (Fin 2) E`. -/
def stdUnipGL {E : Type*} [Field E] (α : E) : GL (Fin 2) E :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (stdUnip α) (by simp [stdUnip])

@[simp]
theorem stdUnipGL_val {E : Type*} [Field E] (α : E) :
    (stdUnipGL α : Matrix (Fin 2) (Fin 2) E) = stdUnip α :=
  rfl

/-- The nilpotent operator `N = symEnd E k (stdUnip α) - id` on `HomogSpace E k`. -/
def unipNilp (E : Type*) [Field E] (k : ℕ) (α : E) :
    HomogSpace E k →ₗ[E] HomogSpace E k :=
  symEnd E k (stdUnip α) - LinearMap.id

/-- The standard flag subspace `flagSubspace E k m ≤ HomogSpace E k`, consisting of all
homogeneous polynomials of `X₁`-degree at most `m`. -/
def flagSubspace (E : Type*) [Field E] (k m : ℕ) : Submodule E (HomogSpace E k) where
  carrier := { p | ∀ j : Fin (k + 1), m < j.val → p.val.coeff (symExp k j) = 0 }
  add_mem' {p q} hp hq j hj := by
    simp [hp j hj, hq j hj]
  zero_mem' j _ := by
    simp
  smul_mem' c {p} hp j hj := by
    simp [hp j hj]

@[simp]
theorem mem_flagSubspace {E : Type*} [Field E] {k m : ℕ} {p : HomogSpace E k} :
    p ∈ flagSubspace E k m ↔ ∀ j : Fin (k + 1), m < j.val → p.val.coeff (symExp k j) = 0 :=
  Iff.rfl

/-- For `m = k`, `flagSubspace E k k` is the whole space `⊤`. -/
theorem flagSubspace_top (E : Type*) [Field E] (k : ℕ) :
    flagSubspace E k k = ⊤ := by
  ext p
  simp only [mem_flagSubspace, Submodule.mem_top, iff_true]
  intro j hj
  omega

/-- The `j`-th monomial lies in `flagSubspace E k m` whenever `j.val ≤ m`. -/
theorem symMonomial_mem_flagSubspace {E : Type*} [Field E] {k m : ℕ} {j : Fin (k + 1)}
    (hj : j.val ≤ m) : symMonomial E k j ∈ flagSubspace E k m := by
  intro i hi
  rw [coeff_symMonomial]
  have hne : j ≠ i := fun h => by subst h; omega
  simp [hne]

/-- For `m ≤ k`, `flagSubspace E k m` equals the span of `{symMonomial E k j | j.val ≤ m}`. -/
theorem flagSubspace_eq_span (E : Type*) [Field E] {k m : ℕ} :
    flagSubspace E k m = Submodule.span E { p | ∃ j : Fin (k + 1), j.val ≤ m ∧
      p = symMonomial E k j } := by
  apply le_antisymm
  · intro p hp
    rw [homogSpace_eq_sum_symMonomial p]
    refine Submodule.sum_mem _ fun j _ => ?_
    by_cases hj : j.val ≤ m
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)
    · have h0 : p.val.coeff (symExp k j) = 0 := hp j (by omega)
      simp [h0]
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, hj, rfl⟩
    exact symMonomial_mem_flagSubspace hj

/-- For `m ≤ k`, `flagSubspace E k m` has dimension `m + 1`. -/
theorem finrank_flagSubspace (E : Type*) [Field E] {k m : ℕ} (hm : m ≤ k) :
    Module.finrank E (flagSubspace E k m) = m + 1 := by
  let e : (Fin (m + 1) → E) ≃ₗ[E] flagSubspace E k m :=
    { toFun := fun c =>
        ⟨∑ i : Fin (m + 1), c i • symMonomial E k ⟨i.val, by omega⟩,
          Submodule.sum_mem _ fun i _ =>
            Submodule.smul_mem _ _ (symMonomial_mem_flagSubspace (Nat.le_of_lt_succ i.isLt))⟩
      invFun := fun p i => p.val.val.coeff (symExp k ⟨i.val, by omega⟩)
      map_add' := fun c₁ c₂ => Subtype.ext (by simp [add_smul, Finset.sum_add_distrib])
      map_smul' := fun a c => Subtype.ext (by simp [Finset.smul_sum, mul_smul])
      left_inv := fun c => by
        ext i
        simp only [Submodule.coe_sum, SetLike.val_smul, MvPolynomial.coeff_sum,
          symMonomial_val, symMonomialPoly_eq_monomial, MvPolynomial.smul_monomial, smul_eq_mul,
          mul_one, MvPolynomial.coeff_monomial, (symExp_injective k).eq_iff]
        have hfin : ∀ j : Fin (m + 1),
            ((⟨j.val, by omega⟩ : Fin (k + 1)) = ⟨i.val, by omega⟩) ↔ j = i := fun j => by
          simp [Fin.ext_iff]
        simp_rw [hfin]
        simp
      right_inv := fun p => by
        apply Subtype.ext
        conv_rhs => rw [homogSpace_eq_sum_symMonomial p.val]
        let emb : Fin (m + 1) ↪ Fin (k + 1) :=
          ⟨fun i => ⟨i.val, by omega⟩, fun i j h => Fin.ext (Fin.mk.inj h)⟩
        change ∑ i : Fin (m + 1),
            p.val.val.coeff (symExp k (emb i)) • symMonomial E k (emb i) = _
        rw [← Finset.sum_map Finset.univ emb
          (fun j => p.val.val.coeff (symExp k j) • symMonomial E k j)]
        refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
        have hgt : m < j.val := by
          by_contra hle
          apply hj
          rw [Finset.mem_map]
          exact ⟨⟨j.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
        simp [p.property j hgt] }
  rw [← e.finrank_eq, Module.finrank_fin_fun]

private lemma choose_pred_self {n : ℕ} (hn : 1 ≤ n) : n.choose (n - 1) = n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel]
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Nat.choose_succ_succ', ih (Nat.succ_pos m), Nat.choose_self]

/-- Exact expansion of `symEnd E k (stdUnip α)` on a monomial basis element. -/
theorem symEnd_stdUnip_symMonomial {E : Type*} [Field E] (k : ℕ) (α : E) (j : Fin (k + 1)) :
    (symEnd E k (stdUnip α) (symMonomial E k j) : MvPolynomial (Fin 2) E) =
      ∑ t ∈ Finset.range (j.val + 1),
        (α ^ (j.val - t) * (j.val.choose t : E)) •
          (MvPolynomial.X 0 ^ (k - t) * MvPolynomial.X 1 ^ t) := by
  rw [symEnd_symMonomial]
  have h00 : stdUnip α 0 0 = 1 := rfl
  have h10 : stdUnip α 1 0 = 0 := rfl
  have h01 : stdUnip α 0 1 = α := rfl
  have h11 : stdUnip α 1 1 = 1 := rfl
  rw [h00, h10, h01, h11, one_smul, zero_smul, add_zero, one_smul, add_comm (α • _),
    add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  have htj : t ≤ j.val := Nat.le_of_lt_succ (Finset.mem_range.mp ht)
  have hjk : j.val ≤ k := Nat.le_of_lt_succ j.isLt
  have hexp : k - j.val + (j.val - t) = k - t := by omega
  rw [smul_pow, MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul, MvPolynomial.C_mul,
    MvPolynomial.C_eq_natCast]
  calc
    MvPolynomial.X (0 : Fin 2) ^ (k - j.val) *
        (MvPolynomial.X 1 ^ t *
          (MvPolynomial.C (α ^ (j.val - t)) * MvPolynomial.X 0 ^ (j.val - t)) *
          (j.val.choose t : MvPolynomial (Fin 2) E))
      = MvPolynomial.C (α ^ (j.val - t)) * (j.val.choose t : MvPolynomial (Fin 2) E) *
          ((MvPolynomial.X 0 ^ (k - j.val) * MvPolynomial.X 0 ^ (j.val - t)) *
            MvPolynomial.X 1 ^ t) := by ring
    _ = MvPolynomial.C (α ^ (j.val - t)) * (j.val.choose t : MvPolynomial (Fin 2) E) *
          (MvPolynomial.X 0 ^ (k - t) * MvPolynomial.X 1 ^ t) := by
        rw [← pow_add, hexp]

/-- Exact expansion of `unipNilp E k α (symMonomial E k j)` in strictly lower `X₁`-degrees. -/
theorem unipNilp_symMonomial_val {E : Type*} [Field E] (k : ℕ) (α : E) (j : Fin (k + 1)) :
    (unipNilp E k α (symMonomial E k j) : MvPolynomial (Fin 2) E) =
      ∑ t ∈ Finset.range j.val,
        (α ^ (j.val - t) * (j.val.choose t : E)) •
          (MvPolynomial.X 0 ^ (k - t) * MvPolynomial.X 1 ^ t) := by
  change (symEnd E k (stdUnip α) (symMonomial E k j) : MvPolynomial (Fin 2) E) -
      (symMonomial E k j : MvPolynomial (Fin 2) E) = _
  rw [symEnd_stdUnip_symMonomial, Finset.sum_range_succ]
  simp [symMonomial_val, symMonomialPoly]

/-- Exact monomial coefficients of `unipNilp E k α (symMonomial E k j)`. -/
theorem coeff_unipNilp_symMonomial {E : Type*} [Field E] (k : ℕ) (α : E) (i j : Fin (k + 1)) :
    (unipNilp E k α (symMonomial E k j)).val.coeff (symExp k i) =
      if i.val < j.val then α ^ (j.val - i.val) * (j.val.choose i.val : E) else 0 := by
  rw [unipNilp_symMonomial_val, MvPolynomial.coeff_sum]
  have hterm : ∀ t ∈ Finset.range j.val,
      (((α ^ (j.val - t) * (j.val.choose t : E)) •
        ((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) E) ^ (k - t) *
          (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) E) ^ t)) :
        MvPolynomial (Fin 2) E).coeff (symExp k i) =
        if t = i.val then α ^ (j.val - t) * (j.val.choose t : E) else 0 := by
    intro t ht
    have htk : t < k + 1 := lt_trans (Finset.mem_range.mp ht) j.isLt
    change ((α ^ (j.val - t) * (j.val.choose t : E)) •
        symMonomialPoly E k ⟨t, htk⟩).coeff (symExp k i) = _
    simp only [symMonomialPoly_eq_monomial, MvPolynomial.smul_monomial, smul_eq_mul, mul_one,
      MvPolynomial.coeff_monomial, (symExp_injective k).eq_iff, Fin.ext_iff]
  rw [Finset.sum_congr rfl hterm]
  simp only [Finset.sum_ite_eq', Finset.mem_range]

/-- `unipNilp E k α` annihilates the top `X₀`-monomial `X₀^k`. -/
@[simp]
theorem unipNilp_symMonomial_zero {E : Type*} [Field E] (k : ℕ) (α : E) :
    unipNilp E k α (symMonomial E k ⟨0, Nat.zero_lt_succ k⟩) = 0 := by
  rw [homogSpace_eq_sum_symMonomial (unipNilp E k α _)]
  apply Finset.sum_eq_zero
  intro i _
  rw [coeff_unipNilp_symMonomial]
  simp

/-- Shift action of `N = symEnd (stdUnip α) - id` on `symMonomial E k j` for `1 ≤ j.val`:
the leading term is `(j * α) • X₀^{k - j + 1} X₁^{j - 1}`, and all remaining terms have
strictly smaller `X₁`-degree (`< j - 1`). -/
theorem unip_shift_action {E : Type*} [Field E] (k : ℕ) (α : E) {j : Fin (k + 1)}
    (hj : 1 ≤ j.val) :
    ∀ i : Fin (k + 1), j.val - 1 ≤ i.val →
      (unipNilp E k α (symMonomial E k j) -
        ((j.val : E) * α) • symMonomial E k ⟨j.val - 1, by omega⟩).val.coeff (symExp k i) = 0 := by
  intro i hi
  simp only [AddSubgroupClass.coe_sub, SetLike.val_smul, mvCoeff_sub, mvCoeff_smul,
    coeff_unipNilp_symMonomial, coeff_symMonomial]
  by_cases hij : i.val = j.val - 1
  · have heq : (⟨j.val - 1, by omega⟩ : Fin (k + 1)) = i := Fin.ext hij.symm
    have hlt : i.val < j.val := by omega
    have hsub : j.val - i.val = 1 := by omega
    rw [ite_eq_left hlt, ite_eq_left heq, hsub, pow_one, hij, choose_pred_self hj]
    ring
  · have hne : (⟨j.val - 1, by omega⟩ : Fin (k + 1)) ≠ i := fun h =>
      hij (congrArg Fin.val h).symm
    have hnotlt : ¬ i.val < j.val := by omega
    simp [hnotlt, hne]

/-- Applying `unipNilp E k α` lowers the flag index by `1` for `m ≥ 1`. -/
theorem unipNilp_mem_flagSubspace {E : Type*} [Field E] {k m : ℕ} (α : E)
    {p : HomogSpace E k} (hp : p ∈ flagSubspace E k m) (hm : 1 ≤ m) :
    unipNilp E k α p ∈ flagSubspace E k (m - 1) := by
  intro i hi
  conv_lhs => rw [homogSpace_eq_sum_symMonomial p]
  simp only [map_sum, map_smul, Submodule.coe_sum, SetLike.val_smul,
    MvPolynomial.coeff_sum, mvCoeff_smul, coeff_unipNilp_symMonomial]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hij : i.val < j.val
  · have hjm : m < j.val := by omega
    rw [hp j hjm, zero_mul]
  · simp [hij]

/-- `unipNilp E k α` vanishes identically on `flagSubspace E k 0`. -/
theorem unipNilp_eq_zero_of_mem_flagSubspace_zero {E : Type*} [Field E] {k : ℕ} (α : E)
    {p : HomogSpace E k} (hp : p ∈ flagSubspace E k 0) :
    unipNilp E k α p = 0 := by
  conv_lhs => rw [homogSpace_eq_sum_symMonomial p]
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : j.val = 0
  · have h0 : j = ⟨0, Nat.zero_lt_succ k⟩ := Fin.ext hj
    rw [h0, map_smul, unipNilp_symMonomial_zero, smul_zero]
  · have h0 : p.val.coeff (symExp k j) = 0 := hp j (by omega)
    simp [h0]

/-- Top surviving `X₁`-coefficient under one application of `unipNilp E k α` on
`flagSubspace E k m` (`1 ≤ m ≤ k`). -/
theorem coeff_unipNilp_top {E : Type*} [Field E] {k m : ℕ} (α : E)
    (hm1 : 1 ≤ m) (hmk : m ≤ k) {p : HomogSpace E k} (hp : p ∈ flagSubspace E k m) :
    (unipNilp E k α p).val.coeff (symExp k ⟨m - 1, by omega⟩) =
      α * (m : E) * p.val.coeff (symExp k ⟨m, by omega⟩) := by
  conv_lhs => rw [homogSpace_eq_sum_symMonomial p]
  simp only [map_sum, map_smul, Submodule.coe_sum, SetLike.val_smul,
    MvPolynomial.coeff_sum, mvCoeff_smul, coeff_unipNilp_symMonomial]
  rw [Finset.sum_eq_single (⟨m, by omega⟩ : Fin (k + 1))]
  · have hlt : m - 1 < m := by omega
    have hsub : m - (m - 1) = 1 := by omega
    rw [ite_eq_left hlt, hsub, pow_one, choose_pred_self hm1]
    ring
  · intro j _ hjm
    by_cases hlt : m - 1 < j.val
    · have hgt : m < j.val := by
        have hne : j.val ≠ m := fun h => hjm (Fin.ext h)
        omega
      rw [hp j hgt, zero_mul]
    · simp [hlt]
  · intro hmem
    exact (hmem (Finset.mem_univ _)).elim

/-- Iterated action of `(unipNilp E k α) ^ r` on `flagSubspace E k m` lowers the flag index by `r`
and multiplies the leading coefficient by `α ^ r * m.descFactorial r`. -/
theorem unipNilp_pow_flag {E : Type*} [Field E] {k m : ℕ} (α : E) (hmk : m ≤ k)
    {p : HomogSpace E k} (hp : p ∈ flagSubspace E k m) :
    ∀ r : ℕ, r ≤ m →
      ((unipNilp E k α ^ r) p ∈ flagSubspace E k (m - r) ∧
        ((unipNilp E k α ^ r) p).val.coeff (symExp k ⟨m - r, by omega⟩) =
          α ^ r * (Nat.descFactorial m r : E) * p.val.coeff (symExp k ⟨m, by omega⟩)) := by
  intro r
  induction r with
  | zero =>
    intro _
    refine ⟨by simpa using hp, ?_⟩
    simp
  | succ r ih =>
    intro hr
    obtain ⟨hmem, hcoeff⟩ := ih (by omega)
    have hstep : (unipNilp E k α ^ (r + 1)) p = unipNilp E k α ((unipNilp E k α ^ r) p) := by
      rw [pow_succ']
      rfl
    have hmem' : (unipNilp E k α ^ (r + 1)) p ∈ flagSubspace E k (m - (r + 1)) := by
      rw [hstep]
      simpa [Nat.sub_sub] using unipNilp_mem_flagSubspace α hmem (by omega)
    refine ⟨hmem', ?_⟩
    rw [hstep]
    have htop := coeff_unipNilp_top α (m := m - r) (by omega) (by omega) hmem
    have hfin : (⟨m - (r + 1), by omega⟩ : Fin (k + 1)) = ⟨m - r - 1, by omega⟩ :=
      Fin.ext (Nat.sub_sub m r 1)
    rw [hfin, htop, hcoeff, Nat.descFactorial_succ, Nat.cast_mul, pow_succ]
    ring

/-- The operator `unipNilp E k α` is nilpotent of index at most `k + 1`, and on every basis
monomial `symMonomial E k j` with `r ≤ j`, the leading coefficient of `(unipNilp ^ r)` is
`α ^ r * j.descFactorial r` (which is nonzero in characteristic zero when `α ≠ 0`). -/
theorem unip_nilpotent_pow {E : Type*} [Field E] (k : ℕ) (α : E) :
    (unipNilp E k α) ^ (k + 1) = 0 ∧
      ∀ (j : Fin (k + 1)) (r : ℕ) (hr : r ≤ j.val),
        ((unipNilp E k α ^ r) (symMonomial E k j)).val.coeff (symExp k ⟨j.val - r, by omega⟩) =
          α ^ r * (Nat.descFactorial j.val r : E) := by
  constructor
  · apply LinearMap.ext
    intro p
    have hp : p ∈ flagSubspace E k k := by
      rw [flagSubspace_top]; exact Submodule.mem_top
    have hk := (unipNilp_pow_flag α le_rfl hp k le_rfl).1
    rw [Nat.sub_self] at hk
    have hstep : (unipNilp E k α ^ (k + 1)) p = unipNilp E k α ((unipNilp E k α ^ k) p) := by
      rw [pow_succ']
      rfl
    rw [hstep, unipNilp_eq_zero_of_mem_flagSubspace_zero α hk, LinearMap.zero_apply]
  · intro j r hr
    have hj := (unipNilp_pow_flag α (Nat.le_of_lt_succ j.isLt)
      (symMonomial_mem_flagSubspace le_rfl) r hr).2
    have hfin : (⟨j.val, by omega⟩ : Fin (k + 1)) = j := Fin.eta j _
    rw [hfin, coeff_symMonomial] at hj
    simpa using hj

/-- In characteristic zero, the leading coefficient `α ^ r * j.descFactorial r` is nonzero
whenever `α ≠ 0` and `r ≤ j`. -/
theorem unip_nilpotent_leading_ne_zero {E : Type*} [Field E] [CharZero E]
    {α : E} (hα : α ≠ 0) {j r : ℕ} (hr : r ≤ j) :
    α ^ r * (Nat.descFactorial j r : E) ≠ 0 := by
  refine mul_ne_zero (pow_ne_zero r hα) ?_
  exact Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hr).ne'

/-- Jordan-block classification of invariant subspaces: over a field of characteristic zero,
every nonzero `stdUnip α`-invariant subspace (`α ≠ 0`) of `HomogSpace E k` equals
`flagSubspace E k m` for some `m ≤ k`. -/
theorem unip_invariant_subspace_classification {E : Type*} [Field E] [CharZero E]
    {k : ℕ} {α : E} (hα : α ≠ 0)
    (W : Submodule E (HomogSpace E k)) (hWne : W ≠ ⊥)
    (hW : W.map (symEnd E k (stdUnip α)) ≤ W) :
    ∃ m ≤ k, W = flagSubspace E k m := by
  classical
  have hWN : ∀ p ∈ W, unipNilp E k α p ∈ W := fun p hp => by
    have h1 : symEnd E k (stdUnip α) p ∈ W := hW (Submodule.mem_map_of_mem hp)
    exact W.sub_mem h1 hp
  have hWN_pow : ∀ r : ℕ, ∀ p ∈ W, (unipNilp E k α ^ r) p ∈ W := by
    intro r
    induction r with
    | zero => intro p hp; exact hp
    | succ r ih =>
      intro p hp
      rw [pow_succ']
      exact hWN _ (ih p hp)
  let S : Finset (Fin (k + 1)) :=
    Finset.univ.filter fun j => ∃ p ∈ W, p.val.coeff (symExp k j) ≠ 0
  have hS : S.Nonempty := by
    obtain ⟨p, hpW, hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWne
    by_contra hEmpty
    rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
    apply hp0
    rw [homogSpace_eq_sum_symMonomial p]
    apply Finset.sum_eq_zero
    intro j _
    have hjnot : j ∉ S := hEmpty ▸ Finset.notMem_empty j
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and,
      not_not] at hjnot
    simp [hjnot p hpW]
  let mFin : Fin (k + 1) := S.max' hS
  have hmFin_mem : mFin ∈ S := Finset.max'_mem S hS
  have hm_le : mFin.val ≤ k := Nat.le_of_lt_succ mFin.isLt
  have hW_le : W ≤ flagSubspace E k mFin.val := by
    intro p hp j hj
    by_contra hne
    have hjS : j ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨p, hp, hne⟩
    have hle : j ≤ mFin := Finset.le_max' S j hjS
    exact not_lt_of_ge hle hj
  obtain ⟨p₀, hp₀W, hp₀coeff⟩ := (Finset.mem_filter.mp hmFin_mem).2
  have hp₀flag : p₀ ∈ flagSubspace E k mFin.val := hW_le hp₀W
  have hflag_le : ∀ d : ℕ, d ≤ mFin.val → flagSubspace E k d ≤ W := by
    intro d
    induction d with
    | zero =>
      intro _ q hq
      have hvm := unipNilp_pow_flag α hm_le hp₀flag mFin.val le_rfl
      have hvW : (unipNilp E k α ^ mFin.val) p₀ ∈ W := hWN_pow mFin.val p₀ hp₀W
      have hv0 : (unipNilp E k α ^ mFin.val) p₀ ∈ flagSubspace E k 0 := by
        simpa [Nat.sub_self] using hvm.1
      set v := (unipNilp E k α ^ mFin.val) p₀
      set γ := v.val.coeff (symExp k ⟨0, Nat.zero_lt_succ k⟩)
      have hγ : γ ≠ 0 := by
        have hEq : γ = α ^ mFin.val * (Nat.descFactorial mFin.val mFin.val : E) *
            p₀.val.coeff (symExp k mFin) := by
          have h1 := hvm.2
          have hfin0 : (⟨mFin.val - mFin.val, by omega⟩ : Fin (k + 1)) =
              ⟨0, Nat.zero_lt_succ k⟩ := by ext; simp
          have hfinm : (⟨mFin.val, by omega⟩ : Fin (k + 1)) = mFin := Fin.eta mFin _
          rwa [hfin0, hfinm] at h1
        rw [hEq]
        exact mul_ne_zero (unip_nilpotent_leading_ne_zero hα le_rfl) hp₀coeff
      have hq_eq : q = (q.val.coeff (symExp k ⟨0, Nat.zero_lt_succ k⟩) / γ) • v := by
        conv_lhs => rw [homogSpace_eq_sum_symMonomial q]
        conv_rhs => arg 2; rw [homogSpace_eq_sum_symMonomial v]
        rw [Finset.sum_eq_single (⟨0, Nat.zero_lt_succ k⟩ : Fin (k + 1)),
          Finset.sum_eq_single (⟨0, Nat.zero_lt_succ k⟩ : Fin (k + 1))]
        · rw [smul_smul, div_mul_cancel₀ _ hγ]
        · intro j _ hj0
          have hpos : 0 < j.val := Nat.pos_of_ne_zero (fun h => hj0 (Fin.ext h))
          simp [hv0 j hpos]
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
        · intro j _ hj0
          have hpos : 0 < j.val := Nat.pos_of_ne_zero (fun h => hj0 (Fin.ext h))
          simp [hq j hpos]
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      rw [hq_eq]
      exact W.smul_mem _ hvW
    | succ d ih =>
      intro hd q hq
      let r := mFin.val - (d + 1)
      have hr : r ≤ mFin.val := Nat.sub_le _ _
      have hvr := unipNilp_pow_flag α hm_le hp₀flag r hr
      have hvW : (unipNilp E k α ^ r) p₀ ∈ W := hWN_pow r p₀ hp₀W
      have hsub : mFin.val - r = d + 1 := by omega
      have hvflag : (unipNilp E k α ^ r) p₀ ∈ flagSubspace E k (d + 1) := by
        simpa [hsub] using hvr.1
      set v := (unipNilp E k α ^ r) p₀
      set γ := v.val.coeff (symExp k ⟨d + 1, by omega⟩)
      have hγ : γ ≠ 0 := by
        have hEq : γ = α ^ r * (Nat.descFactorial mFin.val r : E) *
            p₀.val.coeff (symExp k mFin) := by
          have h1 := hvr.2
          have hfind : (⟨mFin.val - r, by omega⟩ : Fin (k + 1)) = ⟨d + 1, by omega⟩ := by
            ext; omega
          have hfinm : (⟨mFin.val, by omega⟩ : Fin (k + 1)) = mFin := Fin.eta mFin _
          rwa [hfind, hfinm] at h1
        rw [hEq]
        exact mul_ne_zero (unip_nilpotent_leading_ne_zero hα hr) hp₀coeff
      set c := q.val.coeff (symExp k ⟨d + 1, by omega⟩) / γ
      have hq' : q - c • v ∈ flagSubspace E k d := by
        intro j hj
        simp only [AddSubgroupClass.coe_sub, SetLike.val_smul, mvCoeff_sub, mvCoeff_smul]
        by_cases hjd : j.val = d + 1
        · have hjfin : j = ⟨d + 1, by omega⟩ := Fin.ext hjd
          rw [hjfin]
          simp only [c, γ]
          rw [div_mul_cancel₀ _ hγ, sub_self]
        · have hgt : d + 1 < j.val := by omega
          rw [hq j hgt, hvflag j hgt, mul_zero, sub_zero]
      have hq'W : q - c • v ∈ W := ih (by omega) hq'
      have hadd : q = (q - c • v) + c • v := (sub_add_cancel q (c • v)).symm
      rw [hadd]
      exact W.add_mem hq'W (W.smul_mem c hvW)
  exact ⟨mFin.val, hm_le, le_antisymm hW_le (hflag_le mFin.val le_rfl)⟩

/-- Every nonzero proper `stdUnip α`-invariant subspace (`α ≠ 0`, `CharZero E`) contains the
highest `X₀`-monomial `X₀^k` and has vanishing `X₁^k`-coefficient on every element. -/
theorem unip_invariant_proper_subspace_contains_top_X {E : Type*} [Field E] [CharZero E]
    {k : ℕ} {α : E} (hα : α ≠ 0)
    (W : Submodule E (HomogSpace E k)) (hWne : W ≠ ⊥) (hWtop : W ≠ ⊤)
    (hW : W.map (symEnd E k (stdUnip α)) ≤ W) :
    symMonomial E k ⟨0, Nat.zero_lt_succ k⟩ ∈ W ∧
      ∀ p ∈ W, p.val.coeff (Finsupp.single 1 k) = 0 := by
  obtain ⟨m, hmk, rfl⟩ := unip_invariant_subspace_classification hα W hWne hW
  have hmlt : m < k := by
    by_contra hge
    have hmeq : m = k := by omega
    exact hWtop (hmeq ▸ flagSubspace_top E k)
  refine ⟨symMonomial_mem_flagSubspace (Nat.zero_le m), fun p hp => ?_⟩
  rw [← symExp_last k]
  exact hp (Fin.last k) hmlt

end UnipotentFlag

/-! ## Section 3: The unipotent-irreducibility miracle -/

section UnipotentIrreducibility

/-- A subgroup `G ≤ GL₂(E)` is irreducible on `E²` if there is no `1`-dimensional `G`-invariant
subspace of `Fin 2 → E`. -/
def IsIrredSubgroup {E : Type*} [Field E] (G : Subgroup (GL (Fin 2) E)) : Prop :=
  ∀ L : Submodule E (Fin 2 → E), Module.finrank E L = 1 →
    (∀ g ∈ G, L.map (Matrix.mulVecLin (g : Matrix (Fin 2) (Fin 2) E)) = L) → False

/-- An element `u ∈ GL₂(E)` is a nontrivial unipotent if `u ≠ 1` and `(u - 1)² = 0`. -/
def IsNontrivialUnipotent {E : Type*} [Field E] (u : GL (Fin 2) E) : Prop :=
  u ≠ 1 ∧ ((u : Matrix (Fin 2) (Fin 2) E) - 1) ^ 2 = 0

/-- The conjugate subgroup `P G P⁻¹` of `G` by `P`. -/
def conjSubgroup {G : Type*} [Group G] (P : G) (H : Subgroup G) : Subgroup G where
  carrier := { h | P⁻¹ * h * P ∈ H }
  mul_mem' {a b} ha hb := by
    have h : P⁻¹ * (a * b) * P = (P⁻¹ * a * P) * (P⁻¹ * b * P) := by group
    rw [Set.mem_ofPred_eq, h]
    exact H.mul_mem ha hb
  one_mem' := by
    simp
  inv_mem' {a} ha := by
    have h : P⁻¹ * a⁻¹ * P = (P⁻¹ * a * P)⁻¹ := by group
    rw [Set.mem_ofPred_eq, h]
    exact H.inv_mem ha

@[simp]
theorem mem_conjSubgroup {G : Type*} [Group G] {P : G} {H : Subgroup G} {h : G} :
    h ∈ conjSubgroup P H ↔ P⁻¹ * h * P ∈ H :=
  Iff.rfl

/-- Irreducibility on `E²` is preserved under conjugation in `GL₂(E)`. -/
theorem isIrredSubgroup_conj {E : Type*} [Field E] {G : Subgroup (GL (Fin 2) E)}
    (hG : IsIrredSubgroup G) (P : GL (Fin 2) E) :
    IsIrredSubgroup (conjSubgroup P G) := by
  intro L hLdim hLinv
  have hPPinv : (P : Matrix (Fin 2) (Fin 2) E) *
      ((P⁻¹ : GL (Fin 2) E) : Matrix (Fin 2) (Fin 2) E) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hPinvP : ((P⁻¹ : GL (Fin 2) E) : Matrix (Fin 2) (Fin 2) E) *
      (P : Matrix (Fin 2) (Fin 2) E) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  let ePinv : (Fin 2 → E) ≃ₗ[E] (Fin 2 → E) :=
    Matrix.toLin'OfInv hPPinv hPinvP
  let L' : Submodule E (Fin 2 → E) :=
    L.map (Matrix.mulVecLin ((P⁻¹ : GL (Fin 2) E) : Matrix (Fin 2) (Fin 2) E))
  have hL'dim : Module.finrank E L' = 1 := by
    have hEq := ePinv.finrank_map_eq L
    exact hEq.trans hLdim
  refine hG L' hL'dim fun g hg => ?_
  have hPgP : P * g * P⁻¹ ∈ conjSubgroup P G := by
    rw [mem_conjSubgroup]
    simpa [mul_assoc] using hg
  have h1 := hLinv (P * g * P⁻¹) hPgP
  have hmat : (g : Matrix (Fin 2) (Fin 2) E) * ((P⁻¹ : GL (Fin 2) E) : Matrix (Fin 2) (Fin 2) E) =
      ((P⁻¹ : GL (Fin 2) E) : Matrix (Fin 2) (Fin 2) E) *
        ((P * g * P⁻¹ : GL (Fin 2) E) : Matrix (Fin 2) (Fin 2) E) := by
    simp only [Units.val_mul, mul_assoc]
    rw [← mul_assoc ((P⁻¹ : GL (Fin 2) E) : Matrix (Fin 2) (Fin 2) E)
      (P : Matrix (Fin 2) (Fin 2) E), hPinvP, one_mul]
  change (L.map (Matrix.mulVecLin ((P⁻¹ : GL (Fin 2) E) : Matrix (Fin 2) (Fin 2) E))).map
      (Matrix.mulVecLin (g : Matrix (Fin 2) (Fin 2) E)) =
    L.map (Matrix.mulVecLin ((P⁻¹ : GL (Fin 2) E) : Matrix (Fin 2) (Fin 2) E))
  rw [← Submodule.map_comp, ← Matrix.mulVecLin_mul, hmat, Matrix.mulVecLin_mul,
    Submodule.map_comp, h1]

/-- Every nontrivial unipotent element of `GL₂(E)` is conjugate in `GL₂(E)` to
`stdUnipGL 1 = !![1, 1; 0, 1]`. -/
theorem exists_conj_stdUnip_of_unipotent {E : Type*} [Field E] {u : GL (Fin 2) E}
    (hu : IsNontrivialUnipotent u) :
    ∃ P : GL (Fin 2) E, P * u * P⁻¹ = stdUnipGL (1 : E) := by
  set U : Matrix (Fin 2) (Fin 2) E := (u : Matrix (Fin 2) (Fin 2) E)
  set M : Matrix (Fin 2) (Fin 2) E := U - 1
  have hMne : M ≠ 0 := by
    intro h0
    apply hu.1
    apply Units.ext
    exact sub_eq_zero.mp h0
  have hMsq : M * M = 0 := by
    simpa [pow_two] using hu.2
  have hex : ∃ i j : Fin 2, M i j ≠ 0 := by
    by_contra hall
    apply hMne
    ext i j
    by_contra hij
    exact hall ⟨i, j, hij⟩
  obtain ⟨i₀, j₀, hMij⟩ := hex
  let v₂ : Fin 2 → E := Pi.single j₀ (1 : E)
  let v₁ : Fin 2 → E := M *ᵥ v₂
  have hv₁_ne : v₁ ≠ 0 := by
    intro h0
    apply hMij
    have hi := congrFun h0 i₀
    simpa [v₁, v₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.single_apply] using hi
  have hMv₁ : M *ᵥ v₁ = 0 := by
    simp [v₁, Matrix.mulVec_mulVec, hMsq]
  have hUv₁ : U *ᵥ v₁ = v₁ := by
    have hU : U = M + 1 := (sub_add_cancel U 1).symm
    rw [hU, Matrix.add_mulVec, hMv₁, zero_add, Matrix.one_mulVec]
  have hUv₂ : U *ᵥ v₂ = v₁ + v₂ := by
    have hU : U = M + 1 := (sub_add_cancel U 1).symm
    rw [hU, Matrix.add_mulVec, Matrix.one_mulVec]
  let Q : Matrix (Fin 2) (Fin 2) E := !![v₁ 0, v₂ 0; v₁ 1, v₂ 1]
  have hQdet : Q.det ≠ 0 := by
    intro hdet
    have hdet' : v₁ 0 * v₂ 1 - v₂ 0 * v₁ 1 = 0 := by
      simpa [Q, Matrix.det_fin_two_of] using hdet
    have hdep : ∃ c : E, v₂ = c • v₁ := by
      rcases eq_or_ne (v₁ 0) 0 with h0 | h0
      · have h1 : v₁ 1 ≠ 0 := by
          intro h1
          apply hv₁_ne
          ext r
          fin_cases r <;> assumption
        refine ⟨v₂ 1 / v₁ 1, ?_⟩
        ext r
        fin_cases r
        · change v₂ 0 = v₂ 1 / v₁ 1 * v₁ 0
          field_simp [h1]
          linear_combination -hdet'
        · simp only [Pi.smul_apply, smul_eq_mul]
          exact (div_mul_cancel₀ _ h1).symm
      · refine ⟨v₂ 0 / v₁ 0, ?_⟩
        ext r
        fin_cases r
        · simp only [Pi.smul_apply, smul_eq_mul]
          exact (div_mul_cancel₀ _ h0).symm
        · change v₂ 1 = v₂ 0 / v₁ 0 * v₁ 1
          field_simp [h0]
          linear_combination hdet'
    obtain ⟨c, hc⟩ := hdep
    apply hv₁_ne
    calc
      v₁ = M *ᵥ v₂ := rfl
      _ = M *ᵥ (c • v₁) := by rw [hc]
      _ = c • (M *ᵥ v₁) := Matrix.mulVec_smul M c v₁
      _ = 0 := by rw [hMv₁, smul_zero]
  let QGL : GL (Fin 2) E := Matrix.GeneralLinearGroup.mkOfDetNeZero Q hQdet
  refine ⟨QGL⁻¹, ?_⟩
  have hUQ : U * Q = Q * stdUnip (1 : E) := by
    ext r s
    fin_cases r <;> fin_cases s
    · have h0 := congrFun hUv₁ 0
      simpa [Q, stdUnip, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0
    · have h0 := congrFun hUv₂ 0
      simpa [Q, stdUnip, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0
    · have h1 := congrFun hUv₁ 1
      simpa [Q, stdUnip, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h1
    · have h1 := congrFun hUv₂ 1
      simpa [Q, stdUnip, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h1
  have hUQ_GL : u * QGL = QGL * stdUnipGL (1 : E) := Units.ext hUQ
  calc
    QGL⁻¹ * u * (QGL⁻¹)⁻¹ = QGL⁻¹ * (u * QGL) := by group
    _ = QGL⁻¹ * (QGL * stdUnipGL 1) := by rw [hUQ_GL]
    _ = stdUnipGL 1 := by group

private lemma eval_zero_one_homog {E : Type*} [Field E] {k : ℕ} (p : HomogSpace E k) :
    MvPolynomial.eval (![0, 1] : Fin 2 → E) p.val = p.val.coeff (Finsupp.single 1 k) := by
  conv_lhs => rw [homogSpace_eq_sum_symMonomial p]
  simp only [Submodule.coe_sum, SetLike.val_smul, map_sum,
    MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, symMonomial_val, symMonomialPoly,
    map_pow, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one]
  rw [Finset.sum_eq_single (Fin.last k)]
  · simp
  · intro j _ hjk
    have hpos : k - j.val ≠ 0 := by
      have hlt : j.val < k := lt_of_le_of_ne (Nat.le_of_lt_succ j.isLt) (fun h =>
        hjk (Fin.ext h))
      omega
    simp [zero_pow hpos]
  · intro hmem
    exact (hmem (Finset.mem_univ _)).elim

/-- Unipotent-irreducibility theorem (standard unipotent form): if `G ≤ GL₂(E)` is irreducible on
`E²` and contains `stdUnipGL α` with `α ≠ 0`, then `HomogSpace E k` is an irreducible
`G`-representation for every `k : ℕ`. -/
theorem symRep_irreducible_of_irred_and_stdUnip {E : Type*} [Field E] [CharZero E]
    {G : Subgroup (GL (Fin 2) E)} (hG : IsIrredSubgroup G)
    {α : E} (hα : α ≠ 0) (hu : stdUnipGL α ∈ G) (k : ℕ)
    (W : Submodule E (HomogSpace E k))
    (hW : ∀ g ∈ G, W.map (symRep E k g : HomogSpace E k →ₗ[E] HomogSpace E k) ≤ W) :
    W = ⊥ ∨ W = ⊤ := by
  by_cases hk : k = 0
  · subst hk
    by_cases hbot : W = ⊥
    · exact Or.inl hbot
    · right
      obtain ⟨p, hpW, hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      have hp_eq : p = p.val.coeff (symExp 0 0) • symMonomial E 0 0 := by
        simpa [Fin.sum_univ_one] using homogSpace_eq_sum_symMonomial p
      have hc0 : p.val.coeff (symExp 0 0) ≠ 0 := by
        intro hc
        apply hp0
        rw [hp_eq, hc, zero_smul]
      have hbasis_mem : symMonomial E 0 0 ∈ W := by
        have h1 : (p.val.coeff (symExp 0 0))⁻¹ • p = symMonomial E 0 0 := by
          conv_lhs => arg 2; rw [hp_eq]
          rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]
        rw [← h1]
        exact W.smul_mem _ hpW
      rw [eq_top_iff]
      intro q _
      have hq_eq : q = q.val.coeff (symExp 0 0) • symMonomial E 0 0 := by
        simpa [Fin.sum_univ_one] using homogSpace_eq_sum_symMonomial q
      rw [hq_eq]
      exact W.smul_mem _ hbasis_mem
  · by_cases hbot : W = ⊥
    · exact Or.inl hbot
    · right
      by_contra htop
      have hWunip : W.map (symEnd E k (stdUnip α)) ≤ W := hW (stdUnipGL α) hu
      obtain ⟨hX0_mem, hYk_zero⟩ :=
        unip_invariant_proper_subspace_contains_top_X hα W hbot htop hWunip
      have hg10 : ∀ g ∈ G, (g : Matrix (Fin 2) (Fin 2) E) 1 0 = 0 := by
        intro g hg
        let q : HomogSpace E k := symRep E k g (symMonomial E k ⟨0, Nat.zero_lt_succ k⟩)
        have hqW : q ∈ W := hW g hg (Submodule.mem_map_of_mem hX0_mem)
        have hq0 : q.val.coeff (Finsupp.single 1 k) = 0 := hYk_zero q hqW
        have heval : MvPolynomial.eval (![0, 1] : Fin 2 → E) q.val =
            ((g : Matrix (Fin 2) (Fin 2) E) 1 0) ^ k := by
          have hqval : q.val =
              ((g : Matrix (Fin 2) (Fin 2) E) 0 0 • MvPolynomial.X 0 +
                (g : Matrix (Fin 2) (Fin 2) E) 1 0 • MvPolynomial.X 1) ^ k := by
            simpa [q, symRep_apply_val, symEnd_apply_val] using
              symEnd_symMonomial k (g : Matrix (Fin 2) (Fin 2) E) ⟨0, Nat.zero_lt_succ k⟩
          rw [hqval, map_pow, map_add, MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul,
            map_mul, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_C, MvPolynomial.eval_X,
            MvPolynomial.eval_X]
          simp
        have hpow : ((g : Matrix (Fin 2) (Fin 2) E) 1 0) ^ k = 0 := by
          rw [← heval, eval_zero_one_homog q, hq0]
        exact (pow_eq_zero_iff hk).mp hpow
      let e0 : Fin 2 → E := Pi.single (0 : Fin 2) (1 : E)
      have he0_ne : e0 ≠ 0 := by
        intro h
        have h0 := congrFun h 0
        simp [e0] at h0
      let L : Submodule E (Fin 2 → E) := Submodule.span E {e0}
      have hLdim : Module.finrank E L = 1 := finrank_span_singleton he0_ne
      refine hG L hLdim fun g hg => ?_
      have hg_e0 : (g : Matrix (Fin 2) (Fin 2) E) *ᵥ e0 =
          (g : Matrix (Fin 2) (Fin 2) E) 0 0 • e0 := by
        ext i
        fin_cases i
        · simp [e0, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        · simp [e0, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hg10 g hg]
      have hg00 : (g : Matrix (Fin 2) (Fin 2) E) 0 0 ≠ 0 := by
        intro h0
        have hdet : (g : Matrix (Fin 2) (Fin 2) E).det ≠ 0 :=
          Matrix.GeneralLinearGroup.det_ne_zero g
        apply hdet
        rw [Matrix.det_fin_two, h0, hg10 g hg]
        ring
      ext v
      simp only [Submodule.mem_map, L, Submodule.mem_span_singleton]
      constructor
      · rintro ⟨w, ⟨c, rfl⟩, rfl⟩
        refine ⟨c * (g : Matrix (Fin 2) (Fin 2) E) 0 0, ?_⟩
        rw [Matrix.mulVecLin_apply, Matrix.mulVec_smul, hg_e0, smul_smul]
      · rintro ⟨c, rfl⟩
        refine ⟨(c * ((g : Matrix (Fin 2) (Fin 2) E) 0 0)⁻¹) • e0, ⟨_, rfl⟩, ?_⟩
        rw [Matrix.mulVecLin_apply, Matrix.mulVec_smul, hg_e0, smul_smul, mul_assoc,
          inv_mul_cancel₀ hg00, mul_one]

/-- Unipotent-irreducibility theorem (basis-free form): if `G ≤ GL₂(E)` is irreducible on `E²`
and contains any nontrivial unipotent element `u ∈ G`, then `HomogSpace E k` is an irreducible
`G`-representation for every `k : ℕ`. -/
theorem symRep_irreducible_of_irred_and_unipotent {E : Type*} [Field E] [CharZero E]
    {G : Subgroup (GL (Fin 2) E)} (hG : IsIrredSubgroup G)
    {u : GL (Fin 2) E} (huG : u ∈ G) (hu : IsNontrivialUnipotent u) (k : ℕ)
    (W : Submodule E (HomogSpace E k))
    (hW : ∀ g ∈ G, W.map (symRep E k g : HomogSpace E k →ₗ[E] HomogSpace E k) ≤ W) :
    W = ⊥ ∨ W = ⊤ := by
  obtain ⟨P, hP⟩ := exists_conj_stdUnip_of_unipotent hu
  let G' : Subgroup (GL (Fin 2) E) := conjSubgroup P G
  have hG' : IsIrredSubgroup G' := isIrredSubgroup_conj hG P
  have hstd : stdUnipGL (1 : E) ∈ G' := by
    rw [mem_conjSubgroup, ← hP]
    simpa [mul_assoc] using huG
  let W' : Submodule E (HomogSpace E k) :=
    W.map (symRep E k P : HomogSpace E k →ₗ[E] HomogSpace E k)
  have hW' : ∀ h ∈ G',
      W'.map (symRep E k h : HomogSpace E k →ₗ[E] HomogSpace E k) ≤ W' := by
    intro h hh
    have hg : P⁻¹ * h * P ∈ G := hh
    have hcomp :
        (symRep E k h : HomogSpace E k →ₗ[E] HomogSpace E k).comp
            (symRep E k P : HomogSpace E k →ₗ[E] HomogSpace E k) =
          (symRep E k P : HomogSpace E k →ₗ[E] HomogSpace E k).comp
            (symRep E k (P⁻¹ * h * P) : HomogSpace E k →ₗ[E] HomogSpace E k) := by
      have heq : h * P = P * (P⁻¹ * h * P) := by group
      simp only [symRep_toLinearMap, ← Module.End.mul_eq_comp, ← map_mul, ← Units.val_mul, heq]
    calc
      W'.map (symRep E k h : HomogSpace E k →ₗ[E] HomogSpace E k)
        = W.map ((symRep E k h : HomogSpace E k →ₗ[E] HomogSpace E k).comp
            (symRep E k P : HomogSpace E k →ₗ[E] HomogSpace E k)) := by
          rw [← Submodule.map_comp]
      _ = W.map ((symRep E k P : HomogSpace E k →ₗ[E] HomogSpace E k).comp
            (symRep E k (P⁻¹ * h * P) : HomogSpace E k →ₗ[E] HomogSpace E k)) := by
          rw [hcomp]
      _ = (W.map (symRep E k (P⁻¹ * h * P) : HomogSpace E k →ₗ[E] HomogSpace E k)).map
            (symRep E k P : HomogSpace E k →ₗ[E] HomogSpace E k) := by
          rw [Submodule.map_comp]
      _ ≤ W' := Submodule.map_mono (hW _ hg)
  have hback : W'.map (symRep E k P⁻¹ : HomogSpace E k →ₗ[E] HomogSpace E k) = W := by
    rw [← Submodule.map_comp]
    have hid : (symRep E k P⁻¹ : HomogSpace E k →ₗ[E] HomogSpace E k).comp
        (symRep E k P : HomogSpace E k →ₗ[E] HomogSpace E k) = LinearMap.id := by
      simp only [symRep_toLinearMap, ← Module.End.mul_eq_comp, ← map_mul, ← Units.val_mul,
        inv_mul_cancel, Units.val_one, map_one, Module.End.one_eq_id]
    rw [hid, Submodule.map_id]
  rcases symRep_irreducible_of_irred_and_stdUnip hG' one_ne_zero hstd k W' hW' with hbot | htop
  · left
    rw [← hback, hbot, Submodule.map_bot]
  · right
    rw [← hback, htop, eq_top_iff]
    intro p _
    refine ⟨symRep E k P p, Submodule.mem_top, ?_⟩
    change (symRep E k P⁻¹ * symRep E k P) p = p
    rw [← map_mul, inv_mul_cancel, map_one]
    rfl

/-- Twisting `symRep E k` by any `1`-dimensional character `χ : G →* Eˣ` preserves
irreducibility. -/
theorem symRep_twist_irreducible {E : Type*} [Field E] [CharZero E]
    {G : Subgroup (GL (Fin 2) E)} (hG : IsIrredSubgroup G)
    {u : GL (Fin 2) E} (huG : u ∈ G) (hu : IsNontrivialUnipotent u) (k : ℕ)
    (χ : G →* Eˣ) (W : Submodule E (HomogSpace E k))
    (hW : ∀ g : G,
      W.map ((χ g : E) • (symRep E k g.val : HomogSpace E k →ₗ[E] HomogSpace E k)) ≤ W) :
    W = ⊥ ∨ W = ⊤ := by
  refine symRep_irreducible_of_irred_and_unipotent hG huG hu k W fun g hg => ?_
  rintro _ ⟨p, hp, rfl⟩
  have hmem : (χ ⟨g, hg⟩ : E) • symRep E k g p ∈ W :=
    hW ⟨g, hg⟩ (Submodule.mem_map_of_mem hp)
  have hsmul : ((χ ⟨g, hg⟩ : E)⁻¹) • ((χ ⟨g, hg⟩ : E) • symRep E k g p) ∈ W :=
    W.smul_mem _ hmem
  rwa [smul_smul, inv_mul_cancel₀ (Units.ne_zero _), one_smul] at hsmul

/-- The subspace of `G`-invariant vectors in `HomogSpace E k`. -/
def symRepInvariants (E : Type*) [Field E] (k : ℕ) (G : Subgroup (GL (Fin 2) E)) :
    Submodule E (HomogSpace E k) where
  carrier := { p | ∀ g ∈ G, symRep E k g p = p }
  add_mem' {p q} hp hq g hg := by simp [hp g hg, hq g hg]
  zero_mem' g _ := by simp
  smul_mem' c {p} hp g hg := by simp [hp g hg]

/-- For `k ≥ 1`, an irreducible subgroup `G ≤ GL₂(E)` containing a nontrivial unipotent has
no nonzero `G`-invariants in `HomogSpace E k`. -/
theorem symRep_invariants_eq_bot {E : Type*} [Field E] [CharZero E]
    {G : Subgroup (GL (Fin 2) E)} (hG : IsIrredSubgroup G)
    {u : GL (Fin 2) E} (huG : u ∈ G) (hu : IsNontrivialUnipotent u)
    {k : ℕ} (hk : 1 ≤ k) :
    symRepInvariants E k G = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro p hp
  by_contra hp0
  let W : Submodule E (HomogSpace E k) := Submodule.span E {p}
  have hW : ∀ g ∈ G, W.map (symRep E k g : HomogSpace E k →ₗ[E] HomogSpace E k) ≤ W := by
    intro g hg
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
    exact Submodule.mem_span_singleton.mpr ⟨c, by
      rw [map_smul]
      exact congrArg (c • ·) (hp g hg).symm⟩
  rcases symRep_irreducible_of_irred_and_unipotent hG huG hu k W hW with hbot | htop
  · exact hp0 ((Submodule.mem_bot E).mp (hbot ▸ Submodule.subset_span (Set.mem_singleton p)))
  · have hdim1 : Module.finrank E W = 1 := finrank_span_singleton hp0
    have hdim2 : Module.finrank E W = k + 1 := by
      rw [htop, finrank_top, finrank_homogSpace]
    omega

/-- Schur's lemma across distinct degrees: for `j ≠ k`, there is no nonzero `G`-equivariant
linear map from `HomogSpace E j` to any character twist of `HomogSpace E k`. -/
theorem symRep_not_iso_twist_of_ne {E : Type*} [Field E] [CharZero E]
    {G : Subgroup (GL (Fin 2) E)} (hG : IsIrredSubgroup G)
    {u : GL (Fin 2) E} (huG : u ∈ G) (hu : IsNontrivialUnipotent u)
    {j k : ℕ} (hjk : j ≠ k) (χ : G →* Eˣ)
    (f : HomogSpace E j →ₗ[E] HomogSpace E k)
    (hf : ∀ g : G,
      f.comp (symRep E j g.val : HomogSpace E j →ₗ[E] HomogSpace E j) =
        ((χ g : E) • (symRep E k g.val : HomogSpace E k →ₗ[E] HomogSpace E k)).comp f) :
    f = 0 := by
  have hker : ∀ g ∈ G,
      (LinearMap.ker f).map (symRep E j g : HomogSpace E j →ₗ[E] HomogSpace E j) ≤
        LinearMap.ker f := by
    intro g hg
    rintro _ ⟨p, hp, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker] at hp
    rw [LinearMap.mem_ker]
    have h1 := LinearMap.congr_fun (hf ⟨g, hg⟩) p
    simpa [hp] using h1
  rcases symRep_irreducible_of_irred_and_unipotent hG huG hu j (LinearMap.ker f) hker with
      hker_bot | hker_top
  · have hrange : ∀ g : G,
        (LinearMap.range f).map
            ((χ g : E) • (symRep E k g.val : HomogSpace E k →ₗ[E] HomogSpace E k)) ≤
          LinearMap.range f := by
      intro g
      rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
      have h1 := LinearMap.congr_fun (hf g) p
      exact ⟨symRep E j g.val p, h1⟩
    rcases symRep_twist_irreducible hG huG hu k χ (LinearMap.range f) hrange with
        hrange_bot | hrange_top
    · exact LinearMap.range_eq_bot.mp hrange_bot
    · exfalso
      let e : HomogSpace E j ≃ₗ[E] HomogSpace E k :=
        LinearEquiv.ofBijective f
          ⟨LinearMap.ker_eq_bot.mp hker_bot, LinearMap.range_eq_top.mp hrange_top⟩
      have hdim := e.finrank_eq
      rw [finrank_homogSpace, finrank_homogSpace] at hdim
      exact hjk (Nat.succ_injective hdim)
  · exact LinearMap.ker_eq_top.mp hker_top

private lemma conj_pow_eq {R : Type*} [Ring R] {a b x : R} (hab : a * b = 1) (hba : b * a = 1) :
    ∀ n : ℕ, (a * x * b) ^ n = a * x ^ n * b
  | 0 => by simp [hab]
  | n + 1 => by
    rw [pow_succ, pow_succ, conj_pow_eq hab hba n]
    calc
      a * x ^ n * b * (a * x * b) = a * x ^ n * (b * a) * x * b := by
        simp only [mul_assoc]
      _ = a * (x ^ n * x) * b := by rw [hba, mul_one]; simp only [mul_assoc]

/-- Non-isomorphism with a nontrivial character twist: if `u ∈ G` is a nontrivial unipotent
and `χ u ≠ 1`, then there is no nonzero `G`-equivariant linear map from `HomogSpace E k` to
its `χ`-twist. -/
theorem symRep_not_iso_twist_of_char_unip_ne_one {E : Type*} [Field E]
    {G : Subgroup (GL (Fin 2) E)}
    {u : GL (Fin 2) E} (huG : u ∈ G) (hu : IsNontrivialUnipotent u)
    (k : ℕ) (χ : G →* Eˣ) (hχ : χ ⟨u, huG⟩ ≠ 1)
    (f : HomogSpace E k →ₗ[E] HomogSpace E k)
    (hf : ∀ g : G,
      f.comp (symRep E k g.val : HomogSpace E k →ₗ[E] HomogSpace E k) =
        ((χ g : E) • (symRep E k g.val : HomogSpace E k →ₗ[E] HomogSpace E k)).comp f) :
    f = 0 := by
  set T : Module.End E (HomogSpace E k) :=
    (symRep E k u : HomogSpace E k →ₗ[E] HomogSpace E k)
  obtain ⟨P, hP⟩ := exists_conj_stdUnip_of_unipotent hu
  set Q : Module.End E (HomogSpace E k) :=
    (symRep E k P : HomogSpace E k →ₗ[E] HomogSpace E k)
  set Qinv : Module.End E (HomogSpace E k) :=
    (symRep E k P⁻¹ : HomogSpace E k →ₗ[E] HomogSpace E k)
  have hQinvQ : Qinv * Q = 1 := by
    change symEnd E k ((P⁻¹ : GL (Fin 2) E) : Matrix (Fin 2) (Fin 2) E) *
      symEnd E k (P : Matrix (Fin 2) (Fin 2) E) = 1
    rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
  have hQQinv : Q * Qinv = 1 := by
    change symEnd E k (P : Matrix (Fin 2) (Fin 2) E) *
      symEnd E k ((P⁻¹ : GL (Fin 2) E) : Matrix (Fin 2) (Fin 2) E) = 1
    rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
  have hTconj : T - 1 = Qinv * unipNilp E k 1 * Q := by
    have hu_eq : u = P⁻¹ * stdUnipGL 1 * P := by rw [← hP]; group
    have hT : T = Qinv * symEnd E k (stdUnip 1) * Q := by
      change symEnd E k (u : Matrix (Fin 2) (Fin 2) E) = _
      rw [hu_eq, Units.val_mul, Units.val_mul, map_mul, map_mul]
      rfl
    rw [hT, unipNilp]
    ext v
    have hQv : Qinv (Q v) = v := by
      have h1 := LinearMap.congr_fun hQinvQ v
      simpa [mul_apply_eq_comp] using h1
    simp [map_sub, hQv]
  have hTnilp : (T - 1) ^ (k + 1) = 0 := by
    rw [hTconj, conj_pow_eq (R := Module.End E (HomogSpace E k)) hQinvQ hQQinv,
      (unip_nilpotent_pow k (1 : E)).1, mul_zero, zero_mul]
  set c : E := (χ ⟨u, huG⟩ : E)
  have hc0 : c ≠ 0 := Units.ne_zero _
  have hc1 : c ≠ 1 := fun h => hχ (Units.ext h)
  have hcinv1 : c⁻¹ - 1 ≠ 0 := by
    intro h
    apply hc1
    have h1 : c⁻¹ = 1 := sub_eq_zero.mp h
    simpa [h1] using (inv_inv c).symm
  have heig_zero : ∀ w : HomogSpace E k, T w = c⁻¹ • w → w = 0 := by
    intro w hw
    have hTw1 : (T - 1) w = (c⁻¹ - 1) • w := by
      rw [LinearMap.sub_apply, Module.End.one_eq_id, LinearMap.id_apply, hw]
      module
    have hpow : ∀ m : ℕ, ((T - 1) ^ m) w = (c⁻¹ - 1) ^ m • w := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply, ih, map_smul, hTw1,
          smul_smul, ← pow_succ]
    have h0 : (c⁻¹ - 1) ^ (k + 1) • w = 0 := by
      rw [← hpow (k + 1), hTnilp, LinearMap.zero_apply]
    exact (smul_eq_zero.mp h0).resolve_left (pow_ne_zero (k + 1) hcinv1)
  have hstep : ∀ n : ℕ, ∀ v : HomogSpace E k, ((T - 1) ^ n) v = 0 → f v = 0 := by
    intro n
    induction n with
    | zero =>
      intro v hv
      have hv0 : v = 0 := by simpa using hv
      rw [hv0, map_zero]
    | succ n ih =>
      intro v hv
      have h1 : ((T - 1) ^ n) ((T - 1) v) = 0 := by
        rw [pow_succ, Module.End.mul_eq_comp, LinearMap.comp_apply] at hv
        exact hv
      have hfv : f ((T - 1) v) = 0 := ih ((T - 1) v) h1
      have hfTv : f (T v) = f v := by
        rw [LinearMap.sub_apply, Module.End.one_eq_id, LinearMap.id_apply, map_sub,
          sub_eq_zero] at hfv
        exact hfv
      have heq := LinearMap.congr_fun (hf ⟨u, huG⟩) v
      simp only [LinearMap.comp_apply, LinearMap.smul_apply] at heq
      have hTw : T (f v) = c⁻¹ • f v := by
        calc
          T (f v) = c⁻¹ • (c • T (f v)) := by rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]
          _ = c⁻¹ • f (T v) := by rw [← heq]
          _ = c⁻¹ • f v := by rw [hfTv]
      exact heig_zero (f v) hTw
  apply LinearMap.ext
  intro v
  exact hstep (k + 1) v (by rw [hTnilp, LinearMap.zero_apply])

end UnipotentIrreducibility

/-! ## Section 4: Trace formulas, Chebyshev polynomials, and Clebsch–Gordan -/

section TraceChebyshev

/-- Explicit action of a diagonal matrix `diag(α, β)` on the monomial basis of `HomogSpace E k`. -/
theorem symEnd_diag_symMonomial {E : Type*} [Field E] (k : ℕ) (α β : E) (j : Fin (k + 1)) :
    symEnd E k (Matrix.diagonal ![α, β]) (symMonomial E k j) =
      (α ^ (k - j.val) * β ^ j.val) • symMonomial E k j := by
  apply Subtype.ext
  rw [symEnd_symMonomial]
  simp [Matrix.diagonal, smul_pow, symMonomialPoly, smul_smul, mul_comm (β ^ j.val)]

/-- Explicit trace formula on a diagonal `2 × 2` matrix. -/
theorem trace_symEnd_diag {E : Type*} [Field E] (k : ℕ) (α β : E) :
    LinearMap.trace E (HomogSpace E k) (symEnd E k (Matrix.diagonal ![α, β])) =
      ∑ j : Fin (k + 1), α ^ (k - j.val) * β ^ j.val := by
  rw [LinearMap.trace_eq_matrix_trace E (symBasis E k), Matrix.trace]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Matrix.diag_apply, LinearMap.toMatrix_apply, symEnd_diag_symMonomial,
    symMonomialPoly_eq_monomial]

/-- Conjugation invariance of the trace of `symEnd E k`. -/
theorem trace_symEnd_conj {E : Type*} [Field E] (k : ℕ) (P : GL (Fin 2) E)
    (g : Matrix (Fin 2) (Fin 2) E) :
    LinearMap.trace E (HomogSpace E k)
        (symEnd E k ((P : Matrix (Fin 2) (Fin 2) E) * g *
          ((P⁻¹ : GL (Fin 2) E) : Matrix (Fin 2) (Fin 2) E))) =
      LinearMap.trace E (HomogSpace E k) (symEnd E k g) := by
  rw [MonoidHom.map_mul, MonoidHom.map_mul, LinearMap.trace_mul_comm, ← mul_assoc,
    ← MonoidHom.map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, MonoidHom.map_one,
    one_mul]

private def symTraceSum {E : Type*} [CommRing E] (α β : E) (k : ℕ) : E :=
  ∑ j : Fin (k + 1), α ^ (k - j.val) * β ^ j.val

private lemma symTraceSum_zero {E : Type*} [CommRing E] (α β : E) :
    symTraceSum α β 0 = 1 := by
  simp [symTraceSum]

private lemma symTraceSum_one {E : Type*} [CommRing E] (α β : E) :
    symTraceSum α β 1 = α + β := by
  simp [symTraceSum, Fin.sum_univ_two]

private lemma symTraceSum_succ_left {E : Type*} [CommRing E] (α β : E) (k : ℕ) :
    symTraceSum α β (k + 1) = α * symTraceSum α β k + β ^ (k + 1) := by
  rw [symTraceSum, Fin.sum_univ_castSucc, symTraceSum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    have hsub : k + 1 - j.val = (k - j.val) + 1 := by omega
    simp only [Fin.val_castSucc, hsub, pow_succ]
    ring
  · simp

private lemma symTraceSum_succ_right {E : Type*} [CommRing E] (α β : E) (k : ℕ) :
    symTraceSum α β (k + 1) = β * symTraceSum α β k + α ^ (k + 1) := by
  rw [symTraceSum, Fin.sum_univ_succ, symTraceSum, Finset.mul_sum, add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Fin.val_succ, Nat.add_sub_add_right, pow_succ]
    ring
  · simp

private lemma symTraceSum_add_two {E : Type*} [CommRing E] (α β : E) (k : ℕ) :
    symTraceSum α β (k + 2) = (α + β) * symTraceSum α β (k + 1) - (α * β) * symTraceSum α β k := by
  have h1 := symTraceSum_succ_left α β (k + 1)
  have h2 := symTraceSum_succ_left α β k
  linear_combination h1 - β * h2

private lemma symTraceSum_eq_chebyshev {E : Type*} [Field E] [CharZero E]
    {α β d : E} (hd : d ≠ 0) (hdet : α * β = d ^ 2) (k : ℕ) :
    symTraceSum α β k =
      d ^ k * (Polynomial.Chebyshev.U E k).eval ((α + β) / (2 * d)) := by
  have h2 : (2 : E) ≠ 0 := two_ne_zero
  induction k using Nat.twoStepInduction with
  | zero =>
    simp [symTraceSum_zero]
  | one =>
    simp only [symTraceSum_one, pow_one, Nat.cast_one, Polynomial.Chebyshev.U_one,
      Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
    field_simp [h2, hd]
  | more k ih0 ih1 =>
    rw [symTraceSum_add_two, ih0, ih1, hdet]
    have hU : Polynomial.Chebyshev.U E ((k + 2 : ℕ) : ℤ) =
        2 * Polynomial.X * Polynomial.Chebyshev.U E ((k + 1 : ℕ) : ℤ) -
          Polynomial.Chebyshev.U E (k : ℤ) := by
      push_cast
      exact Polynomial.Chebyshev.U_add_two E (k : ℤ)
    rw [hU, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_X]
    have h2d : 2 * d * ((α + β) / (2 * d)) = α + β := by
      field_simp [h2, hd]
    calc
      (α + β) * (d ^ (k + 1) * (Polynomial.Chebyshev.U E (↑(k + 1))).eval ((α + β) / (2 * d))) -
          d ^ 2 * (d ^ k * (Polynomial.Chebyshev.U E (↑k)).eval ((α + β) / (2 * d)))
        = (2 * d * ((α + β) / (2 * d))) *
            (d ^ (k + 1) * (Polynomial.Chebyshev.U E (↑(k + 1))).eval ((α + β) / (2 * d))) -
            d ^ 2 * (d ^ k * (Polynomial.Chebyshev.U E (↑k)).eval ((α + β) / (2 * d))) := by
          rw [h2d]
      _ = d ^ (k + 2) *
            (2 * ((α + β) / (2 * d)) *
              (Polynomial.Chebyshev.U E (↑(k + 1))).eval ((α + β) / (2 * d)) -
              (Polynomial.Chebyshev.U E (↑k)).eval ((α + β) / (2 * d))) := by
          ring

/-- If `g : Matrix (Fin 2) (Fin 2) E` is conjugate in `GL₂(E)` to `diag(α, β)` with
`α * β = d ^ 2` (`d ≠ 0`), then the trace of `symEnd E k g` equals
`d ^ k * (Polynomial.Chebyshev.U E k).eval ((α + β) / (2 * d))`. -/
theorem trace_symEnd_eq_chebyshev_of_eigenvalues {E : Type*} [Field E] [CharZero E]
    (k : ℕ) (g : Matrix (Fin 2) (Fin 2) E) (α β d : E)
    (P : GL (Fin 2) E)
    (hconj : (P : Matrix (Fin 2) (Fin 2) E) * g *
        ((P⁻¹ : GL (Fin 2) E) : Matrix (Fin 2) (Fin 2) E) = Matrix.diagonal ![α, β])
    (hd : d ≠ 0) (hdet : α * β = d ^ 2) :
    LinearMap.trace E (HomogSpace E k) (symEnd E k g) =
      d ^ k * (Polynomial.Chebyshev.U E k).eval ((α + β) / (2 * d)) := by
  rw [← trace_symEnd_conj k P g, hconj, trace_symEnd_diag]
  exact symTraceSum_eq_chebyshev hd hdet k

private lemma symTraceSum_eq_sum_range {E : Type*} [CommRing E] (α β : E) (k : ℕ) :
    symTraceSum α β k = ∑ j ∈ Finset.range (k + 1), α ^ (k - j) * β ^ j := by
  rw [symTraceSum, Fin.sum_univ_eq_sum_range (fun j => α ^ (k - j) * β ^ j)]

private lemma symTraceSum_split {E : Type*} [CommRing E] (α β : E) (a b : ℕ) :
    symTraceSum α β (a + b + 2) =
      α ^ (b + 2) * symTraceSum α β a + α ^ (b + 1) * β ^ (a + 1) +
        β ^ (a + 2) * symTraceSum α β b := by
  rw [symTraceSum_eq_sum_range, symTraceSum_eq_sum_range, symTraceSum_eq_sum_range,
    show a + b + 2 + 1 = (a + 2) + (b + 1) by omega, Finset.sum_range_add,
    Finset.sum_range_succ, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hja : j ≤ a := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      have hexp : a + b + 2 - j = (b + 2) + (a - j) := by omega
      rw [hexp, pow_add, mul_assoc]
    · have hexp : a + b + 2 - (a + 1) = b + 1 := by omega
      rw [hexp]
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hib : i ≤ b := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hexp : a + b + 2 - (a + 2 + i) = b - i := by omega
    rw [hexp, pow_add]
    ring

private lemma symTraceSum_succ_mul_succ {E : Type*} [CommRing E] (α β : E) (a b : ℕ) :
    symTraceSum α β (a + 1) * symTraceSum α β (b + 1) =
      symTraceSum α β (a + b + 2) + (α * β) * (symTraceSum α β a * symTraceSum α β b) := by
  rw [symTraceSum_succ_left, symTraceSum_succ_right, symTraceSum_split]
  ring

private lemma symTraceSum_clebschGordan {E : Type*} [CommRing E] (α β : E) :
    ∀ a b : ℕ,
      symTraceSum α β a * symTraceSum α β b =
        ∑ r ∈ Finset.range (min a b + 1), (α * β) ^ r * symTraceSum α β (a + b - 2 * r) := by
  intro a
  induction a with
  | zero =>
    intro b
    simp [symTraceSum_zero]
  | succ a ih =>
    intro b
    cases b with
    | zero =>
      simp [symTraceSum_zero]
    | succ b =>
      rw [symTraceSum_succ_mul_succ, ih b, Finset.mul_sum,
        show min (a + 1) (b + 1) = min a b + 1 by omega]
      rw [Finset.sum_range_succ' (fun r =>
        (α * β) ^ r * symTraceSum α β (a + 1 + (b + 1) - 2 * r)), add_comm]
      refine congrArg₂ (fun x y : E => x + y) ?_ ?_
      · refine Finset.sum_congr rfl fun r _ => ?_
        have hsub : a + 1 + (b + 1) - 2 * (r + 1) = a + b - 2 * r := by omega
        rw [hsub, pow_succ']
        ring
      · simp [show a + 1 + (b + 1) = a + b + 2 by omega]

/-- Clebsch–Gordan trace identity for diagonalizable `2 × 2` matrices:
`trace (symEnd E a g) * trace (symEnd E b g)` equals
`∑ r ≤ min a b, g.det ^ r * trace (symEnd E (a + b - 2 * r) g)`. -/
theorem trace_symEnd_tensor_clebschGordan {E : Type*} [Field E]
    (a b : ℕ) (g : Matrix (Fin 2) (Fin 2) E) (α β : E) (P : GL (Fin 2) E)
    (hconj : (P : Matrix (Fin 2) (Fin 2) E) * g *
        ((P⁻¹ : GL (Fin 2) E) : Matrix (Fin 2) (Fin 2) E) = Matrix.diagonal ![α, β]) :
    LinearMap.trace E (HomogSpace E a) (symEnd E a g) *
        LinearMap.trace E (HomogSpace E b) (symEnd E b g) =
      ∑ r ∈ Finset.range (min a b + 1),
        g.det ^ r * LinearMap.trace E (HomogSpace E (a + b - 2 * r))
          (symEnd E (a + b - 2 * r) g) := by
  have hdet : g.det = α * β := by
    have h1 := congrArg Matrix.det hconj
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h1
    have hP : (P : Matrix (Fin 2) (Fin 2) E).det *
        ((P⁻¹ : GL (Fin 2) E) : Matrix (Fin 2) (Fin 2) E).det = 1 := by
      rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
    calc
      g.det = (P : Matrix (Fin 2) (Fin 2) E).det * g.det *
          ((P⁻¹ : GL (Fin 2) E) : Matrix (Fin 2) (Fin 2) E).det := by
        linear_combination -g.det * hP
      _ = α * β := h1
  have htr : ∀ k : ℕ,
      LinearMap.trace E (HomogSpace E k) (symEnd E k g) = symTraceSum α β k := fun k => by
    rw [← trace_symEnd_conj k P g, hconj, trace_symEnd_diag, symTraceSum]
  simp_rw [htr, hdet]
  exact symTraceSum_clebschGordan α β a b

end TraceChebyshev

end Paley.Arithmetic.SL2SymPower
