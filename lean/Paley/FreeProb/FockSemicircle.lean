/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Tree.FreeProductRealization
public import Paley.Quartet.FreeModel
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic

/-!
# Semicircular shifts and the bilinear Schwinger–Dyson equation

The scalar shift counts walks on the half-line. In the free model each tail carries
a copy of the coefficient space. Creation inserts the distinguished vector at the head.
Removing the *last* letter splits the positive levels into copies of the whole space.
This gives the resolvent equation even when the coefficient vector state is nontracial.
The upper bound uses only the creation covariance and completion of a square.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.FreeProb.Fock

open Paley.Tree Paley.Tree.Realization ContinuousLinearMap
open scoped RealInnerProductSpace ENNReal

variable {I J E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Restrict a Hilbert sum to a subfamily. -/
def restrict (e : I ↪ J) : Blocks J E →L[ℝ] Blocks I E :=
  LinearMap.mkContinuous (𝕜 := ℝ)
    { toFun := fun x : Blocks J E =>
        (⟨fun i => x (e i), memℓp_gen
          (((lp.memℓp x).summable (by norm_num)).comp_injective e.injective)⟩ : Blocks I E)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 fun x => by
      rw [one_mul]
      refine lp.norm_le_of_forall_sum_le (by norm_num) (norm_nonneg _) fun s => ?_
      change ∑ i ∈ s, ‖x (e i)‖ ^ (2 : ℝ≥0∞).toReal ≤ _
      simpa only [Finset.sum_map] using
        lp.sum_rpow_le_norm_rpow (by norm_num) x (s.map e)

variable [CompleteSpace E]

/-- Extension by zero along an embedding. -/
def push (e : I ↪ J) : Blocks I E →L[ℝ] Blocks J E := adjoint (restrict e)

theorem push_image (e : I ↪ J) (x : Blocks I E) (i : I) : push e x (e i) = x i := by
  classical
  refine ext_inner_left ℝ fun v => ?_
  have h : restrict e (lp.single 2 (e i) v) = (lp.single 2 i v : Blocks I E) := by
    refine lp.ext (funext fun j => ?_)
    change (lp.single 2 (e i) v : Blocks J E) (e j) = _
    by_cases hj : j = i
    · subst j
      simp
    · rw [lp.single_apply_ne _ _ _ (e.injective.ne hj), lp.single_apply_ne _ _ _ hj]
  rw [← lp.inner_single_left (𝕜 := ℝ) (e i) v (push e x), push, adjoint_inner_right,
    h, lp.inner_single_left]

theorem push_outside (e : I ↪ J) (x : Blocks I E) (j : J) (hj : ∀ i, e i ≠ j) :
    push e x j = 0 := by
  classical
  refine ext_inner_left ℝ fun v => ?_
  have h : restrict e (lp.single 2 j v : Blocks J E) = 0 := by
    exact lp.ext (funext fun i => lp.single_apply_ne (E := fun _ => E) 2 j v (hj i))
  rw [← lp.inner_single_left (𝕜 := ℝ) j v (push e x), push, adjoint_inner_right,
    h, inner_zero_left, inner_zero_right]

omit [CompleteSpace E] in
theorem norm_restrict_le (e : I ↪ J) : ‖restrict (E := E) e‖ ≤ 1 := by
  unfold restrict
  apply LinearMap.mkContinuous_norm_le
  exact zero_le_one

/-- The tensor amplification with a fixed Hilbert space of coefficients. -/
abbrev AmpFock (H : Type) [NormedAddCommGroup H] := Blocks ℕ H

def nextIndex : ℕ ↪ ℕ := ⟨Nat.succ, Nat.succ_injective⟩

def ampCreate : AmpFock E →L[ℝ] AmpFock E := push nextIndex

def ampAnnihilate : AmpFock E →L[ℝ] AmpFock E := restrict nextIndex

theorem ampCreate_zero (x : AmpFock E) : ampCreate x 0 = 0 :=
  push_outside nextIndex x 0 Nat.succ_ne_zero

theorem ampCreate_succ (x : AmpFock E) (n : ℕ) : ampCreate x (n + 1) = x n :=
  push_image nextIndex x n

omit [CompleteSpace E] in
theorem ampAnnihilate_apply (x : AmpFock E) (n : ℕ) :
    ampAnnihilate x n = x (n + 1) := rfl

theorem amp_adjoint (x y : AmpFock E) : ⟪ampCreate x, y⟫ = ⟪x, ampAnnihilate y⟫ :=
  adjoint_inner_left _ _ _

theorem ampCreate_commute (T : E →L[ℝ] E) (x : AmpFock E) :
    ampCreate (amplify ℕ T x) = amplify ℕ T (ampCreate x) := by
  refine lp.ext (funext fun n => ?_)
  cases n <;> simp [amplify_apply, ampCreate_zero, ampCreate_succ]

omit [CompleteSpace E] in
theorem ampAnnihilate_commute (T : E →L[ℝ] E) (x : AmpFock E) :
    ampAnnihilate (amplify ℕ T x) = amplify ℕ T (ampAnnihilate x) := rfl

def ampV : AmpFock E →L[ℝ] AmpFock E := ampCreate + ampAnnihilate

theorem ampV_commute (T : E →L[ℝ] E) (x : AmpFock E) :
    ampV (amplify ℕ T x) = amplify ℕ T (ampV x) := by
  rw [ampV, add_apply, ampCreate_commute, ampAnnihilate_commute, add_apply, map_add]

section Scalar

abbrev FockH := AmpFock ℝ

def vacuum : FockH := lp.single 2 0 1

def create : FockH →L[ℝ] FockH := ampCreate

def annihilate : FockH →L[ℝ] FockH := ampAnnihilate

def semicircleOp : FockH →L[ℝ] FockH := create + annihilate

@[simp] theorem create_zero (x : FockH) : create x 0 = 0 := ampCreate_zero x

@[simp] theorem create_succ (x : FockH) (n : ℕ) : create x (n + 1) = x n :=
  ampCreate_succ x n

@[simp] theorem annihilate_apply (x : FockH) (n : ℕ) :
    annihilate x n = x (n + 1) := rfl

@[simp] theorem vacuum_inner (x : FockH) : ⟪vacuum, x⟫ = x 0 := by
  simp [vacuum, lp.inner_single_left]

theorem annihilate_adjoint (x y : FockH) : ⟪create x, y⟫ = ⟪x, annihilate y⟫ :=
  amp_adjoint x y

theorem annihilate_comp_create : annihilate.comp create = 1 :=
  ContinuousLinearMap.ext fun x => lp.ext (funext (create_succ x))

theorem create_isometry (x : FockH) : ‖create x‖ = ‖x‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (create x)), ← real_inner_self_eq_norm_sq,
    annihilate_adjoint, ← comp_apply, annihilate_comp_create, one_apply_eq_self,
    real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

theorem create_comp_annihilate (x : FockH) :
    create (annihilate x) = x - ⟪vacuum, x⟫ • vacuum := by
  refine lp.ext (funext fun n => ?_)
  rw [vacuum_inner]
  change create (annihilate x) n = x n - x 0 * vacuum n
  cases n <;> simp [vacuum]

theorem semicircleOp_symm : SymOp semicircleOp := by
  intro x y
  rw [semicircleOp, add_apply, add_apply, inner_add_left, inner_add_right,
    annihilate_adjoint, real_inner_comm y (annihilate x), ← annihilate_adjoint y x,
    real_inner_comm x (create y), add_comm]

theorem norm_annihilate : ‖annihilate‖ ≤ 1 := norm_restrict_le nextIndex

theorem norm_semicircleOp : ‖semicircleOp‖ ≤ 2 := by
  have h : ‖create‖ = ‖annihilate‖ := adjoint.norm_map annihilate
  exact (norm_add_le create annihilate).trans (by linarith [norm_annihilate])

theorem spectrum_semicircleOp : spectrum ℝ semicircleOp ⊆ Set.Icc (-2) 2 := by
  intro z hz
  have h := (spectrum.norm_le_norm_of_mem hz).trans norm_semicircleOp
  exact abs_le.mp (by rwa [← Real.norm_eq_abs])

private theorem walk_zero (n : ℕ) :
    (semicircleOp ^ (n + 1)) vacuum 0 = (semicircleOp ^ n) vacuum 1 := by
  rw [pow_succ', mul_apply_eq_comp, show ∀ x, semicircleOp x 0 = x 1 from fun x => by
    change create x 0 + annihilate x 0 = _
    rw [create_zero, zero_add, annihilate_apply]]

private theorem walk_succ (n j : ℕ) :
    (semicircleOp ^ (n + 1)) vacuum (j + 1) =
      (semicircleOp ^ n) vacuum j + (semicircleOp ^ n) vacuum (j + 2) := by
  rw [pow_succ', mul_apply_eq_comp]
  change create _ (j + 1) + annihilate _ (j + 1) = _
  rw [create_succ, annihilate_apply]

/-- Reflection at the forbidden level −1 counts all paths ending at height `j`. -/
theorem walk_even (n j k : ℕ) (h : n + j = 2 * k) :
    (semicircleOp ^ n) vacuum j =
      (n.choose k : ℝ) - n.choose (k + 1) := by
  induction n generalizing j k with
  | zero =>
    by_cases hj : j = 0
    · have hk : k = 0 := by omega
      simp [vacuum, hj, hk]
    · have hk : 0 < k := by omega
      simp [vacuum, hj, Nat.choose_eq_zero_of_lt hk]
  | succ n ih =>
    cases j with
    | zero =>
      obtain _ | k := k
      · omega
      have he := Nat.choose_symm_of_eq_add (show n = k + (k + 1) by omega)
      rw [walk_zero, ih 1 (k + 1) (by omega), Nat.choose_succ_succ,
        Nat.choose_succ_succ, he]
      push_cast
      ring
    | succ j =>
      obtain _ | k := k
      · omega
      rw [walk_succ, ih j k (by omega), ih (j + 2) (k + 1) (by omega),
        Nat.choose_succ_succ, Nat.choose_succ_succ]
      push_cast
      ring

theorem walk_odd (n j k : ℕ) (h : n + j = 2 * k + 1) :
    (semicircleOp ^ n) vacuum j = 0 := by
  induction n generalizing j k with
  | zero => simp [vacuum, show j ≠ 0 by omega]
  | succ n ih =>
    cases j with
    | zero => rw [walk_zero, ih 1 k (by omega)]
    | succ j => rw [walk_succ, ih j (k - 1) (by omega), ih (j + 2) k (by omega), add_zero]

theorem moment_even (k : ℕ) :
    ⟪vacuum, (semicircleOp ^ (2 * k)) vacuum⟫ = (Quartet.catalan k : ℝ) := by
  rw [vacuum_inner, walk_even _ _ k (by omega)]
  have h := Nat.choose_succ_right_eq (2 * k) k
  rw [show 2 * k - k = k by omega] at h
  have hle : (2 * k).choose (k + 1) ≤ (2 * k).choose k := by nlinarith
  have he : (2 * k).choose k =
      (k + 1) * ((2 * k).choose k - (2 * k).choose (k + 1)) := by
    rw [Nat.mul_sub]
    rw [Nat.mul_comm (k + 1) ((2 * k).choose (k + 1)), h]
    rw [add_mul, one_mul, Nat.mul_comm k, Nat.add_sub_cancel_left]
  unfold Quartet.catalan
  conv_rhs => rw [he, Nat.mul_div_cancel_left _ (Nat.succ_pos k)]
  rw [Nat.cast_sub hle]

theorem moment_odd (k : ℕ) : ⟪vacuum, (semicircleOp ^ (2 * k + 1)) vacuum⟫ = 0 := by
  rw [vacuum_inner, walk_odd _ _ k (by omega)]

open Polynomial Quartet

theorem moment_integral (n : ℕ) :
    ⟪vacuum, (semicircleOp ^ n) vacuum⟫ =
      ∫ x in (-2 : ℝ)..2, x ^ n * semicircleDensity x := by
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · rw [show n = 2 * k by omega, moment_even, integral_semicircle_pow_even]
  · rw [hk, moment_odd, integral_semicircle_pow_odd]

/-- The vacuum law of the Jacobi operator, tested on any real polynomial. -/
theorem semicircle_polynomial (p : ℝ[X]) :
    ⟪vacuum, aeval semicircleOp p vacuum⟫ =
      ∫ x in (-2 : ℝ)..2, semicircleDensity x * p.eval x := by
  have hi (q : ℝ[X]) : IntervalIntegrable (fun x => semicircleDensity x * q.eval x)
      MeasureTheory.volume (-2) 2 :=
    (continuous_semicircleDensity.mul (Polynomial.continuous q)).intervalIntegrable _ _
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, add_apply, inner_add_right, eval_add, mul_add, hp, hq]
    exact (intervalIntegral.integral_add (hi p) (hi q)).symm
  | monomial n a =>
    rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, mul_apply_eq_comp, smul_apply,
      one_apply_eq_self, real_inner_smul_right, moment_integral,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [eval_monomial]
    ring

end Scalar

section Inverse

variable {T : E →L[ℝ] E} {z : ℝ}

theorem outside_isUnit (hz : ‖T‖ < |z|) : IsUnit (z • (1 : E →L[ℝ] E) - T) := by
  rw [← Algebra.algebraMap_eq_smul_one]
  exact mem_resolventSet_of_norm_lt (by rwa [Real.norm_eq_abs])

omit [CompleteSpace E] in
theorem rightInv (hu : IsUnit T) (x : E) : T (Ring.inverse T x) = x := by
  rw [← mul_apply_eq_comp, Ring.mul_inverse_cancel _ hu, one_apply_eq_self]

omit [CompleteSpace E] in
theorem leftInv (hu : IsUnit T) (x : E) : Ring.inverse T (T x) = x := by
  rw [← mul_apply_eq_comp, Ring.inverse_mul_cancel _ hu, one_apply_eq_self]

omit [CompleteSpace E] in
theorem symm_inverse (hs : SymOp T) (hu : IsUnit T) : SymOp (Ring.inverse T : E →L[ℝ] E) := by
  intro x y
  simpa only [rightInv hu] using (hs (Ring.inverse T x) (Ring.inverse T y)).symm

end Inverse

section ScalarResolvent

variable {z : ℝ}

def scalarPencil (z : ℝ) := z • (1 : FockH →L[ℝ] FockH) - semicircleOp

theorem scalar_isUnit (hz : 2 < z) : IsUnit (scalarPencil z) :=
  outside_isUnit (norm_semicircleOp.trans_lt (hz.trans_le (le_abs_self _)))

def greenVector (z : ℝ) := Ring.inverse (scalarPencil z) vacuum

def cauchy (z : ℝ) := ⟪vacuum, greenVector z⟫

private theorem scalar_split (x : FockH) :
    scalarPencil z (annihilate x) = annihilate (scalarPencil z x) + ⟪vacuum, x⟫ • vacuum := by
  have h : annihilate (create x) = x := by
    rw [← comp_apply, annihilate_comp_create, one_apply_eq_self]
  simp only [scalarPencil, sub_apply, smul_apply, one_apply_eq_self, semicircleOp,
    add_apply, map_sub, map_smul, map_add, h, create_comp_annihilate]
  abel

/-- The tail solves the same resolvent problem with a rescaled source. -/
theorem green_tail (hz : 2 < z) : annihilate (greenVector z) = cauchy z • greenVector z := by
  have hv : annihilate vacuum = 0 := lp.ext (funext fun n => by simp [vacuum])
  have he := scalar_split (z := z) (greenVector z)
  rw [greenVector, rightInv (scalar_isUnit hz), hv, zero_add] at he
  rw [greenVector, ← leftInv (scalar_isUnit hz) (annihilate _), he, map_smul]
  rfl

theorem cauchy_quadratic (hz : 2 < z) : cauchy z * (z - cauchy z) = 1 := by
  have h := congrArg (fun x : FockH => ⟪vacuum, x⟫) (rightInv (scalar_isUnit hz) vacuum)
  change ⟪vacuum, z • greenVector z - (create _ + annihilate (greenVector z))⟫ = _ at h
  rw [inner_sub_right, real_inner_smul_right, inner_add_right, green_tail hz,
    real_inner_smul_right, vacuum_inner (create _), create_zero,
    show ⟪vacuum, vacuum⟫ = 1 by simp [vacuum]] at h
  unfold cauchy at h ⊢
  linarith only [h]

theorem cauchy_fixed (hz : 2 < z) : cauchy z = (z - cauchy z)⁻¹ :=
  eq_inv_of_mul_eq_one_left (cauchy_quadratic hz)

/-- Contractivity of the backward shift selects the smaller root. -/
theorem cauchy_formula (hz : 2 < z) :
    cauchy z = (z - Real.sqrt (z ^ 2 - 4)) / 2 := by
  have hq := cauchy_quadratic hz
  have hn : 0 < ‖greenVector z‖ := by
    refine norm_pos_iff.mpr fun h => ?_
    simp [cauchy, h] at hq
  have hl := annihilate.le_of_opNorm_le norm_annihilate (greenVector z)
  rw [green_tail hz, norm_smul, Real.norm_eq_abs] at hl
  have hg := (le_abs_self _).trans (le_of_mul_le_mul_right hl hn)
  have he : z ^ 2 - 4 = (z - 2 * cauchy z) ^ 2 := by nlinarith only [hq]
  rw [he, Real.sqrt_sq (by linarith only [hg, hz])]
  ring

end ScalarResolvent

/-! ## The free word representation -/

/-- A word consists of a head in `H` and a tail of basis indices. -/
abbrev Words (I H : Type) [NormedAddCommGroup H] := Blocks (List I) H

/-- The concrete model with head space ℓ²(I). -/
abbrev FreeFock (I : Type) := Words I (Blocks I ℝ)

def standardBasis (I : Type) : HilbertBasis I ℝ (Blocks I ℝ) :=
  ⟨LinearIsometryEquiv.refl ℝ _⟩

/-- Any unit vector can serve as the distinguished basis vector. -/
theorem pointed_basis (u : E) (hu : ‖u‖ = 1) :
    ∃ (s : Set E) (b : HilbertBasis s ℝ E) (o : s), b o = u := by
  have h : Orthonormal ℝ ((↑) : ({u} : Set E) → E) := by
    constructor
    · rintro ⟨x, hx⟩
      rw [Subtype.coe_mk, Set.mem_singleton_iff.mp hx, hu]
    · intro i j hij
      exact (hij (Subsingleton.elim i j)).elim
  obtain ⟨s, b, hs, hb⟩ := h.exists_hilbertBasis_extension
  exact ⟨s, b, ⟨u, hs (Set.mem_singleton u)⟩, by rw [hb]⟩

def lift (I : Type) := amplify (E := E) (List I)

omit [CompleteSpace E] in
theorem lift_apply (D : E →L[ℝ] E) (x : Words I E) (t : List I) :
    lift I D x t = D (x t) := rfl

/-- On the flattened Hilbert sum the shift is just an embedding of indices. -/
def prepend (o : I) : List I × I ↪ List I × I where
  toFun p := (p.2 :: p.1, o)
  inj' := by
    rintro ⟨t,i⟩ ⟨s,j⟩ h
    simp only [Prod.mk.injEq, List.cons.injEq] at h
    exact Prod.ext h.1.2 h.1.1

variable (b : HilbertBasis I ℝ E) (o : I)

def freeCreate := transport (blockBasis (List I) b).repr (push (prepend o))

def freePop := transport (blockBasis (List I) b).repr (restrict (prepend o))

def V := freeCreate b o + freePop b o

theorem free_adjoint (x y : Words I E) : ⟪freeCreate b o x, y⟫ = ⟪x, freePop b o y⟫ := by
  let U := (blockBasis (List I) b).repr
  rw [← U.inner_map_map (freeCreate _ _ x), ← U.inner_map_map x, freeCreate, freePop,
    transport_apply, transport_apply, push, adjoint_inner_left]

theorem freeCreate_nil (x : Words I E) : freeCreate b o x [] = 0 := by
  apply b.repr.injective
  rw [map_zero]
  refine lp.ext (funext fun i => ?_)
  rw [HilbertBasis.repr_apply_apply, ← blockBasis_coord b _ ([], i), freeCreate,
    transport_apply]
  exact push_outside _ _ _ fun p h => List.cons_ne_nil _ _ (congrArg Prod.fst h)

theorem freeCreate_cons (x : Words I E) (i : I) (t : List I) :
    freeCreate b o x (i :: t) = ⟪b i, x t⟫ • b o := by
  classical
  apply b.repr.injective
  refine lp.ext (funext fun j => ?_)
  rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply,
    real_inner_smul_right, orthonormal_iff_ite.mp b.orthonormal,
    ← blockBasis_coord b _ (i :: t, j), freeCreate, transport_apply]
  by_cases h : j = o
  · subst j
    rw [ite_eq_left rfl, mul_one, ← blockBasis_coord b x (t, i)]
    exact push_image (prepend o) _ (t, i)
  · rw [ite_eq_right h, mul_zero]
    exact push_outside _ _ _ fun p he => h (congrArg Prod.snd he).symm

theorem freePop_coord (x : Words I E) (i : I) (t : List I) :
    ⟪b i, freePop b o x t⟫ = ⟪b o, x (i :: t)⟫ := by
  rw [← blockBasis_coord b _ (t, i), freePop, transport_apply,
    ← blockBasis_coord b x (i :: t, o)]
  rfl

omit [CompleteSpace E] in
theorem free_ext {x y : Words I E} (h : ∀ i t, ⟪b i, x t⟫ = ⟪b i, y t⟫) : x = y := by
  refine lp.ext (funext fun t => b.repr.injective (lp.ext (funext fun i => ?_)))
  rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply, h]

theorem standard_coord (i : I) (x : Blocks I ℝ) : ⟪standardBasis I i, x⟫ = x i :=
  ((standardBasis I).repr_apply_apply x i).symm

theorem word_create (x : FreeFock I) (i j : I) (t : List I) [DecidableEq I] :
    freeCreate (standardBasis I) o x (i :: t) j = if j = o then x t i else 0 := by
  rw [freeCreate_cons, ← standard_coord, real_inner_smul_right, standard_coord,
    orthonormal_iff_ite.mp (standardBasis I).orthonormal]
  split <;> simp

theorem word_pop (x : FreeFock I) (i : I) (t : List I) :
    freePop (standardBasis I) o x t i = x (i :: t) o := by
  rw [← standard_coord, freePop_coord, standard_coord]

/-- Voiculescu's scalar covariance for the entire head algebra. -/
theorem free_covariance (a : E →L[ℝ] E) (x : Words I E) :
    freePop b o (lift I a (freeCreate b o x)) = ⟪b o, a (b o)⟫ • x := by
  apply free_ext b
  intro i t
  rw [freePop_coord, lift_apply, freeCreate_cons, map_smul, real_inner_smul_right]
  change _ = ⟪b i, ⟪b o, a (b o)⟫ • x t⟫
  rw [real_inner_smul_right, mul_comm]

omit [CompleteSpace E] in
theorem basis_unit (i : I) : ⟪b i, b i⟫ = 1 := by
  classical
  rw [orthonormal_iff_ite.mp b.orthonormal, ite_eq_left rfl]

@[simp] theorem freePop_create (x : Words I E) :
    freePop b o (freeCreate b o x) = x := by
  have h := free_covariance b o 1 x
  rw [map_one, one_apply_eq_self, one_apply_eq_self, basis_unit, one_smul] at h
  exact h

theorem freePop_comp_create : (freePop b o).comp (freeCreate b o) = 1 :=
  ContinuousLinearMap.ext (freePop_create b o)

/-- The defect is the projection onto the kernel of annihilation. It includes all
nonempty tails whose head is orthogonal to the distinguished vector. -/
def defect := 1 - freeCreate b o * freePop b o

theorem freeCreate_comp_pop : freeCreate b o * freePop b o = 1 - defect b o := by
  rw [defect, sub_sub_cancel]

theorem defect_nil (x : Words I E) : defect b o x [] = x [] := by
  change x [] - freeCreate b o (freePop b o x) [] = _
  rw [freeCreate_nil, sub_zero]

theorem defect_cons (x : Words I E) (i : I) (t : List I) :
    defect b o x (i :: t) = x (i :: t) - ⟪b o, x (i :: t)⟫ • b o := by
  change x (i :: t) - freeCreate b o (freePop b o x) (i :: t) = _
  rw [freeCreate_cons, freePop_coord]

theorem defect_proj : OrthoProj (defect b o) := by
  constructor
  · intro x y
    simp only [defect, sub_apply, one_apply_eq_self, mul_apply_eq_comp, inner_sub_left,
      inner_sub_right, free_adjoint]
    rw [real_inner_comm (freeCreate _ _ _), free_adjoint, real_inner_comm (freePop _ _ x)]
  · intro x
    simp only [defect, sub_apply, one_apply_eq_self, mul_apply_eq_comp, map_sub,
      freePop_create, sub_self, sub_zero]

open scoped Classical in
/-- Embed the empty-tail sector. -/
def root : E →L[ℝ] Words I E :=
  lp.singleContinuousLinearMap ℝ (fun _ : List I => E) 2 []

omit [CompleteSpace E] in
@[simp] theorem root_nil (x : E) : root (I := I) x [] = x := by
  classical
  exact lp.single_apply_self (E := fun _ : List I => E) 2 [] x

omit [CompleteSpace E] in
@[simp] theorem root_cons (x : E) (i : I) (t : List I) : root x (i :: t) = 0 := by
  classical
  exact lp.single_apply_ne (E := fun _ => E) 2 [] x (List.cons_ne_nil i t)

omit [CompleteSpace E] in
theorem root_inner (u : E) (x : Words I E) : ⟪root u, x⟫ = ⟪u, x []⟫ := by
  classical
  exact lp.inner_single_left (𝕜 := ℝ) [] u x

/-- The projection onto the entire empty-tail copy of the coefficient space. -/
def levelZero : Words I E →L[ℝ] Words I E :=
  root.comp (lp.evalCLM ℝ (fun _ : List I => E) 2 [])

omit [CompleteSpace E] in
theorem levelZero_proj : OrthoProj (levelZero (I := I) (E := E)) := by
  constructor
  · intro x y
    change ⟪root (x []), y⟫ = ⟪x, root (y [])⟫
    rw [root_inner, real_inner_comm (root _), root_inner, real_inner_comm]
  · intro x
    change root (I := I) (root (I := I) (x []) []) = root (x [])
    rw [root_nil]

/-- On the positive levels the range projection also projects each head onto `b o`. -/
theorem free_range :
    freeCreate b o * freePop b o =
      lift I (Realization.vacuum (b o)) * (1 - levelZero) := by
  refine ContinuousLinearMap.ext fun x => lp.ext (funext fun t => ?_)
  change freeCreate b o (freePop b o x) t = ⟪b o, x t - root (x []) t⟫ • b o
  cases t with
  | nil => rw [freeCreate_nil, root_nil, sub_self, inner_zero_right, zero_smul]
  | cons i t => rw [freeCreate_cons, freePop_coord, root_cons, sub_zero]

/-- A single letter with a nonvacuum head witnesses the difference between the two
projections whenever the coefficient space has dimension at least two. -/
theorem defect_ne_levelZero {j : I} (hj : o ≠ j) : defect b o ≠ levelZero := by
  classical
  intro he
  let x : Words I E := lp.single 2 [o] (b j)
  have hx : x [o] = b j := lp.single_apply_self (E := fun _ : List I => E) _ _ _
  have h : defect b o x [o] = root (x []) [o] := by rw [he]; rfl
  rw [defect_cons, hx, orthonormal_iff_ite.mp b.orthonormal, ite_eq_right hj, zero_smul,
    sub_zero, root_cons] at h
  have hn := b.orthonormal.1 j
  rw [h, norm_zero] at hn
  exact zero_ne_one hn

@[simp] theorem freePop_root (u : E) : freePop b o (root u) = 0 := by
  apply free_ext b
  intro i t
  rw [freePop_coord, root_cons, inner_zero_right]
  exact (inner_zero_right _).symm

theorem norm_freeCreate (x : Words I E) : ‖freeCreate b o x‖ = ‖x‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (freeCreate b o x)), ← real_inner_self_eq_norm_sq,
    free_adjoint, freePop_create, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

theorem norm_V : ‖V b o‖ ≤ 2 := by
  have hc : ‖freeCreate b o‖ ≤ 1 :=
    opNorm_le_bound _ zero_le_one fun x => by rw [norm_freeCreate, one_mul]
  have ha : freePop b o = adjoint (freeCreate b o) := by
    refine ContinuousLinearMap.ext fun x => ext_inner_left ℝ fun y => ?_
    rw [adjoint_inner_right, free_adjoint]
  refine (norm_add_le _ _).trans ?_
  rw [ha, adjoint.norm_map]
  linarith only [hc]

theorem V_symm : SymOp (V b o) := by
  intro x y
  rw [V, add_apply, add_apply, inner_add_left, inner_add_right, free_adjoint,
    real_inner_comm y (freePop _ _ x), ← free_adjoint b o y x, real_inner_comm x (freeCreate _ _ y),
    add_comm]

/-! ## The two-source covariance -/

abbrev Moment := Matrix (Fin 2) (Fin 2) ℝ

/-- The two sources are the pointed vector and its image under the coefficient. -/
def moments (u : E) (D R : E →L[ℝ] E) : Moment :=
  !![⟪u, R u⟫, ⟪u, R (D u)⟫; ⟪u, D (R u)⟫, ⟪u, D (R (D u))⟫]

/-- The row `[D, I]` applied to the matrix and its transpose column. -/
def sigmaOp (D : E →L[ℝ] E) (M : Moment) : E →L[ℝ] E :=
  D * (M 0 0 • D + M 0 1 • 1) + (M 1 0 • D + M 1 1 • 1)

def precision (z : ℝ) (A D : E →L[ℝ] E) (M : Moment) :=
  z • (1 : E →L[ℝ] E) - A - sigmaOp D M

def Phi (u : E) (z : ℝ) (A D : E →L[ℝ] E) (M : Moment) :=
  moments u D (Ring.inverse (precision z A D M))

section Matrix

variable {A D R : E →L[ℝ] E} {M N : Moment} {z : ℝ}

omit [CompleteSpace E] in
theorem moments_symm (u : E) (hd : SymOp D) (hr : SymOp R) :
    (moments u D R).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  have he : ⟪u, D (R u)⟫ = ⟪u, R (D u)⟫ := by
    rw [← hd, real_inner_comm, hr]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [moments, he]

omit [CompleteSpace E] in
theorem sigma_symm (hd : SymOp D) (M : Moment) : SymOp (sigmaOp D M) := by
  intro x y
  simp only [sigmaOp, add_apply, smul_apply, mul_apply_eq_comp, one_apply_eq_self,
    map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, hd _ _]

omit [CompleteSpace E] in
theorem precision_symm (ha : SymOp A) (hd : SymOp D) (z : ℝ) (M : Moment) :
    SymOp (precision z A D M) := by
  intro x y
  simp only [precision, sub_apply, smul_apply, one_apply_eq_self, inner_sub_left,
    inner_sub_right, real_inner_smul_left, real_inner_smul_right, ha _ _, sigma_symm hd M x y]

omit [CompleteSpace E] in
theorem sigma_form (hd : SymOp D) (M : Moment) (x : E) :
    ⟪x, sigmaOp D M x⟫ =
      let y : Column 2 E := WithLp.toLp 2 ![D x, x]
      ⟪y, matrixLift M y⟫ := by
  simp only [sigmaOp, add_apply, smul_apply, mul_apply_eq_comp, one_apply_eq_self,
    matrixLift, PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, inner_add_right, ← hd _ _]

omit [CompleteSpace E] in
theorem sigma_mono (hd : SymOp D) (hm : (M - N).PosSemidef) :
    PosOp (sigmaOp D M - sigmaOp D N : E →L[ℝ] E) := by
  intro x
  rw [sub_apply, inner_sub_right, sigma_form hd, sigma_form hd, sub_nonneg]
  exact matrixLift_le hm _

end Matrix

/-- Bilinear semicircular perturbation of the lifted operator. -/
def Y (A D : E →L[ℝ] E) := lift I A + V b o * lift I D + lift I D * V b o

def up (D : E →L[ℝ] E) := freeCreate b o * lift I D + lift I D * freeCreate b o

def down (D : E →L[ℝ] E) := lift I D * freePop b o + freePop b o * lift I D

theorem Y_split (A D : E →L[ℝ] E) : Y b o A D = lift I A + up b o D + down b o D := by
  unfold Y up down V
  rw [add_mul, mul_add]
  abel

variable {A D : E →L[ℝ] E} {z : ℝ}

theorem up_adjoint (hd : SymOp D) (x y : Words I E) :
    ⟪up b o D x, y⟫ = ⟪x, down b o D y⟫ := by
  have h : SymOp (lift I D) := amplify_symm hd _
  simp only [up, down, add_apply, mul_apply_eq_comp, inner_add_left, inner_add_right,
    free_adjoint, h _ _]

theorem Y_symm (ha : SymOp A) (hd : SymOp D) : SymOp (Y b o A D) := by
  intro x y
  have h : SymOp (lift I A) := amplify_symm ha _
  rw [Y_split, add_apply, add_apply, add_apply, add_apply, inner_add_left, inner_add_left,
    inner_add_right, inner_add_right, h, up_adjoint b o hd, real_inner_comm y (down _ _ _ x),
    ← up_adjoint b o hd y x, real_inner_comm x (up _ _ _ y)]
  abel

/-- The covariance of the bilinear creation operator closes on four matrix entries. -/
theorem up_covariance (D R : E →L[ℝ] E) (x : Words I E) :
    down b o D (lift I R (up b o D x)) =
      lift I (sigmaOp D (moments (b o) D R)) x := by
  have cov (T : E →L[ℝ] E) (v : Words I E) := free_covariance b o T v
  simp only [up, down, add_apply, mul_apply_eq_comp, map_add]
  have hm (T U : E →L[ℝ] E) (v : Words I E) :
      lift I T (lift I U v) = lift I (T * U) v := rfl
  simp only [hm, cov]
  simp only [sigmaOp, moments, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    map_mul, map_add,
    map_smul, map_one, mul_apply_eq_comp, add_apply, smul_apply, one_apply_eq_self]
  abel

/-! ## The Lehner inequality and the supersolution bound -/

section Lehner

variable {T Z : E →L[ℝ] E}

omit [CompleteSpace E] in
/-- Complete the square in the precision `T`, with `Z` its right inverse. -/
theorem lehner (ht : SymOp T) (hp : PosOp T) (hi : ∀ x, T (Z x) = x) (x y : E) :
    2 * ⟪x, y⟫ ≤ ⟪x, T x⟫ + ⟪y, Z y⟫ := by
  have h := hp (x - Z y)
  rw [map_sub, hi, inner_sub_left, inner_sub_right, inner_sub_right, ← ht (Z y) x, hi,
    real_inner_comm x y, real_inner_comm y (Z y)] at h
  linarith only [h]

omit [CompleteSpace E] in
/-- For the cross term `B L + L* B` the vector in the last form is `B (L x)`. -/
theorem lehner_bounded {B L Lstar : E →L[ℝ] E} (hb : SymOp B)
    (hl : ∀ x y, ⟪L x, y⟫ = ⟪x, Lstar y⟫) (hs : SymOp Z) (hp : PosOp Z)
    (hu : IsUnit Z) (x : E) :
    ⟪x, (B * L + Lstar * B) x⟫ ≤
      ⟪x, Ring.inverse Z x⟫ + ⟪L x, B (Z (B (L x)))⟫ := by
  rw [add_apply, mul_apply_eq_comp, mul_apply_eq_comp, inner_add_right, ← hl,
    ← hb (L x) x, real_inner_comm x (B (L x)), ← hb (L x) (Z _), ← two_mul,
    add_comm (⟪x, Ring.inverse Z x⟫)]
  rw [real_inner_comm (B (L x)) x]
  exact lehner hs hp (rightInv hu) (B (L x)) x

theorem positive_unit {c : ℝ} (hc : 0 < c) (h : ∀ x, c * ⟪x, x⟫ ≤ ⟪x, T x⟫) :
    IsUnit T := by
  have hb : IsCoercive ((innerSL ℝ).comp T) := by
    refine ⟨c, hc, fun x => ?_⟩
    change _ ≤ ⟪T x, x⟫
    rw [real_inner_comm, mul_assoc, ← sq, ← real_inner_self_eq_norm_sq]
    exact h x
  let e := hb.continuousLinearEquivOfBilin
  have he (x : E) : T x = e x :=
    hb.unique_continuousLinearEquivOfBilin (v := x) (f := T x) (fun _ => rfl)
  refine isUnit_iff_exists.mpr ⟨e.symm.toContinuousLinearMap, ?_, ?_⟩
  · refine ContinuousLinearMap.ext fun x => ?_
    change T (e.symm x) = x
    rw [he, e.apply_symm_apply]
  · refine ContinuousLinearMap.ext fun x => ?_
    change e.symm (T x) = x
    rw [he, e.symm_apply_apply]

end Lehner

/-- A trial precision on the head gives a bound on the entire free product. -/
theorem trial_bound (hd : SymOp D) {T : E →L[ℝ] E}
    (ht : SymOp T) (hp : PosOp T) (hu : IsUnit T) (x : Words I E) :
    ⟪x, Y b o A D x⟫ ≤ ⟪x, lift I A x⟫ + ⟪x, lift I T x⟫ +
      ⟪x, lift I (sigmaOp D (moments (b o) D (Ring.inverse T))) x⟫ := by
  have hr (v : Words I E) : lift I T (lift I (Ring.inverse T) v) = v :=
    lp.ext (funext fun t => rightInv hu (v t))
  have h := lehner (T := lift I T) (amplify_symm ht _) (amplify_pos hp _) hr x (up b o D x)
  rw [up_adjoint b o hd, up_covariance] at h
  rw [Y_split, add_apply, add_apply, inner_add_right, inner_add_right,
    ← up_adjoint b o hd, real_inner_comm x (up b o D x)]
  linarith only [h]

/-- The non-strict matrix supersolution suffices. Positivity of `M` itself is redundant. -/
theorem supersolution_bound (ha : SymOp A) (hd : SymOp D) {M : Moment} {c : ℝ}
    (hc : 0 < c) (hp : ∀ v, c * ⟪v, v⟫ ≤ ⟪v, precision z A D M v⟫)
    (hm : (M - Phi (b o) z A D M).PosSemidef) (x : Words I E) :
    ⟪x, Y b o A D x⟫ ≤ z * ⟪x, x⟫ := by
  have ht : PosOp (precision z A D M) :=
    fun v => (mul_nonneg hc.le real_inner_self_nonneg).trans (hp v)
  have h := trial_bound b o (A := A) hd (precision_symm ha hd z M) ht (positive_unit hc hp) x
  have hm' : PosOp (lift I (sigmaOp D M - sigmaOp D (Phi (b o) z A D M))) :=
    amplify_pos (sigma_mono hd hm) _
  have hle := hm' x
  rw [map_sub, sub_apply, inner_sub_right] at hle
  unfold Phi at hle
  simp only [precision, map_sub, map_smul, map_one, sub_apply, smul_apply, one_apply_eq_self,
    inner_sub_right, real_inner_smul_right] at h hle
  linarith only [h, hle]


/-! ## Schur complement at the empty tail -/

omit [CompleteSpace E] in
theorem norm_lift (I : Type) (T : E →L[ℝ] E) : ‖lift I T‖ ≤ ‖T‖ := by
  refine opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  refine (lp.norm_mono (x := lift I T x) (y := ‖T‖ • x) (by norm_num)
    (block_le T x)).trans_eq ?_
  rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _)]

theorem norm_Y (A D : E →L[ℝ] E) : ‖Y b o A D‖ ≤ ‖A‖ + 4 * ‖D‖ := by
  have h₁ := (norm_mul_le (V b o) (lift I D)).trans
    (mul_le_mul (norm_V b o) (norm_lift I D) (norm_nonneg _) (by norm_num))
  have h₂ := (norm_mul_le (lift I D) (V b o)).trans
    (mul_le_mul (norm_lift I D) (norm_V b o) (norm_nonneg (V b o)) (norm_nonneg D))
  unfold Y
  refine (norm_add_le (lift I A + V b o * lift I D) (lift I D * V b o)).trans ?_
  linarith only [h₁, h₂, norm_add_le (lift I A) (V b o * lift I D), norm_lift I A]

def pencil (z : ℝ) (A D : E →L[ℝ] E) := z • (1 : Words I E →L[ℝ] Words I E) - Y b o A D

theorem pencil_isUnit (hz : ‖A‖ + 4 * ‖D‖ < |z|) : IsUnit (pencil b o z A D) :=
  outside_isUnit ((norm_Y b o A D).trans_lt hz)

/-- The head corner of the full resolvent. -/
def G (z : ℝ) (A D : E →L[ℝ] E) : E →L[ℝ] E :=
  (lp.evalCLM ℝ (fun _ : List I => E) 2 []).comp
    ((Ring.inverse (pencil b o z A D)).comp root)

theorem G_apply (v : E) : G b o z A D v = Ring.inverse (pencil b o z A D) (root v) [] := rfl

theorem G_symm (ha : SymOp A) (hd : SymOp D) (hu : IsUnit (pencil b o z A D)) :
    SymOp (G b o z A D) := by
  have hs : SymOp (pencil b o z A D) := by
    intro x y
    simp only [pencil, sub_apply, smul_apply, one_apply_eq_self, inner_sub_left,
      inner_sub_right, real_inner_smul_left, real_inner_smul_right, Y_symm b o ha hd x y]
  intro x y
  rw [G_apply, G_apply, real_inner_comm y, ← root_inner, ← symm_inverse hs hu,
    real_inner_comm, root_inner]

def lastLetter (i : I) : List I ↪ List I :=
  ⟨fun t => t ++ [i], fun _ _ => List.append_cancel_right⟩

def branch (i : I) : Words I E →L[ℝ] Words I E := restrict (lastLetter i)

omit [CompleteSpace E] in
theorem branch_apply (i : I) (x : Words I E) (t : List I) : branch i x t = x (t ++ [i]) := rfl

omit [CompleteSpace E] in
theorem branch_lift (i : I) (T : E →L[ℝ] E) (x : Words I E) :
    branch i (lift I T x) = lift I T (branch i x) := rfl

omit [CompleteSpace E] in
theorem branch_root (i : I) (v : E) : branch i (root v) = 0 := by
  refine lp.ext (funext fun t => ?_)
  rw [branch_apply]
  cases t <;> exact root_cons _ _ _

theorem branch_pop (i : I) (x : Words I E) :
    branch i (freePop b o x) = freePop b o (branch i x) := by
  apply free_ext b
  intro j t
  rw [branch_apply, freePop_coord, freePop_coord, branch_apply]
  rfl

theorem branch_down (i : I) (D : E →L[ℝ] E) (x : Words I E) :
    branch i (down b o D x) = down b o D (branch i x) := by
  simp only [down, add_apply, mul_apply_eq_comp, map_add, branch_pop, branch_lift]

theorem up_nil (D : E →L[ℝ] E) (x : Words I E) : up b o D x [] = 0 := by
  change freeCreate b o (lift I D x) [] + D (freeCreate b o x []) = 0
  rw [freeCreate_nil, freeCreate_nil, map_zero, add_zero]

theorem up_cons (D : E →L[ℝ] E) (x : Words I E) (i : I) (t : List I) :
    up b o D x (i :: t) = ⟪b i, D (x t)⟫ • b o + D (⟪b i, x t⟫ • b o) := by
  change freeCreate b o (lift I D x) (i :: t) + D (freeCreate b o x (i :: t)) = _
  rw [freeCreate_cons, freeCreate_cons, lift_apply]

/-- Cutting a branch exposes just one boundary term. -/
theorem branch_up (i : I) (D : E →L[ℝ] E) (x : Words I E) :
    branch i (up b o D x) = up b o D (branch i x) + root (up b o D x [i]) := by
  refine lp.ext (funext fun t => ?_)
  change up b o D x (t ++ [i]) = up b o D (branch i x) t + root (up b o D x [i]) t
  cases t with
  | nil => rw [up_nil, root_nil, zero_add, List.nil_append]
  | cons j t => rw [List.cons_append, up_cons, up_cons, root_cons, add_zero, branch_apply]

theorem branch_pencil (i : I) (x : Words I E) :
    pencil b o z A D (branch i x) =
      branch i (pencil b o z A D x) + root (up b o D x [i]) := by
  simp only [pencil, Y_split, sub_apply, smul_apply, one_apply_eq_self, add_apply,
    map_sub, map_add, map_smul, branch_down, branch_up, branch_lift]
  abel

theorem branch_green (hu : IsUnit (pencil b o z A D)) (i : I) (v : E) :
    let x := Ring.inverse (pencil b o z A D) (root v)
    x [i] = G b o z A D (up b o D x [i]) := by
  let x := Ring.inverse (pencil b o z A D) (root v)
  have hx : pencil b o z A D x = root v := rightInv hu _
  have he := branch_pencil b o (z := z) (A := A) (D := D) i x
  rw [hx, branch_root, zero_add] at he
  change branch i x [] = G b o z A D (up b o D x [i])
  rw [G_apply, ← he, leftInv hu]

private theorem pop_nil_congr {x y : Words I E} (h : ∀ i, x [i] = y [i]) :
    freePop b o x [] = freePop b o y [] := by
  apply b.repr.injective
  refine lp.ext (funext fun i => ?_)
  rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply, freePop_coord,
    freePop_coord, h]

theorem down_nil_congr {x y : Words I E} (D : E →L[ℝ] E) (h : ∀ i, x [i] = y [i]) :
    down b o D x [] = down b o D y [] := by
  have h' (i : I) : lift I D x [i] = lift I D y [i] := congrArg D (h i)
  change D (freePop b o x []) + freePop b o (lift I D x) [] =
    D (freePop b o y []) + freePop b o (lift I D y) []
  rw [pop_nil_congr b o h, pop_nil_congr b o h']

/-- The branch calculation only requires invertibility of the full pencil. -/
theorem schur_complement (hu : IsUnit (pencil b o z A D)) (v : E) :
    precision z A D (moments (b o) D (G b o z A D)) (G b o z A D v) = v := by
  let x := Ring.inverse (pencil b o z A D) (root v)
  have hx : pencil b o z A D x = root v := rightInv hu _
  have he : down b o D x [] = down b o D (lift I (G b o z A D) (up b o D x)) [] :=
    down_nil_congr b o D fun i => branch_green b o hu i v
  rw [up_covariance, lift_apply] at he
  have h := congrArg (fun y : Words I E => y []) hx
  rw [pencil, Y_split] at h
  change z • x [] - (A (x []) + up b o D x [] + down b o D x []) = root (I := I) v [] at h
  rw [root_nil, up_nil, add_zero, he, ← sub_sub] at h
  exact h

/-- Exact bilinear matrix Schwinger–Dyson equation, on both exterior rays. -/
theorem schwinger_dyson (ha : SymOp A) (hd : SymOp D) (hz : ‖A‖ + 4 * ‖D‖ < |z|) :
    G b o z A D * (z • 1 - A - sigmaOp D (moments (b o) D (G b o z A D))) = 1 := by
  have hu := pencil_isUnit b o hz
  refine ContinuousLinearMap.ext fun x => ext_inner_left ℝ fun y => ?_
  change ⟪y, G b o z A D (precision z A D (moments (b o) D (G b o z A D)) x)⟫ = ⟪y, x⟫
  rw [← G_symm b o ha hd hu, ← precision_symm ha hd, schur_complement b o hu]

theorem green_inverse (ha : SymOp A) (hd : SymOp D) (hz : ‖A‖ + 4 * ‖D‖ < |z|) :
    G b o z A D = Ring.inverse (precision z A D (moments (b o) D (G b o z A D))) := by
  let T := precision z A D (moments (b o) D (G b o z A D))
  have hl : G b o z A D * T = 1 := schwinger_dyson b o ha hd hz
  have hr : T * G b o z A D = 1 :=
    ContinuousLinearMap.ext (schur_complement b o (pencil_isUnit b o hz))
  have hu : IsUnit T := isUnit_iff_exists.mpr ⟨_, hr, hl⟩
  change _ = Ring.inverse T
  rw [← one_mul (Ring.inverse T), ← hl, mul_assoc, Ring.mul_inverse_cancel _ hu, mul_one]

theorem matrix_fixed_point (ha : SymOp A) (hd : SymOp D) (hz : ‖A‖ + 4 * ‖D‖ < |z|) :
    let M := moments (b o) D (G b o z A D)
    M = Phi (b o) z A D M :=
  congrArg (moments (b o) D) (green_inverse b o ha hd hz)

/-! ## The distribution of the free shift and alternating centered products -/

open Polynomial

@[simp] theorem defect_create (x : Words I E) : defect b o (freeCreate b o x) = 0 := by
  rw [defect, sub_apply, one_apply_eq_self, mul_apply_eq_comp, freePop_create, sub_self]

theorem defect_kernel {x : Words I E} (hx : freePop b o x = 0) : defect b o x = x := by
  rw [defect, sub_apply, one_apply_eq_self, mul_apply_eq_comp, hx, map_zero, sub_zero]

/-- On each wandering vector the same half-line walk computes every level. -/
theorem wandering_walk {x : Words I E} (hx : freePop b o x = 0) (n j : ℕ) :
    defect b o ((freePop b o ^ j) ((V b o ^ n) x)) =
      (semicircleOp ^ n) vacuum j • x := by
  induction n generalizing j with
  | zero =>
    cases j with
    | zero => rw [pow_zero, pow_zero, pow_zero, one_apply_eq_self, one_apply_eq_self,
        one_apply_eq_self, defect_kernel b o hx, vacuum, lp.single_apply_self, one_smul]
    | succ j =>
      rw [pow_zero, one_apply_eq_self, pow_succ, mul_apply_eq_comp, hx, map_zero, map_zero]
      simp [vacuum]
  | succ n ih =>
    have hv (v : Words I E) : V b o v = freeCreate b o v + freePop b o v := rfl
    rw [pow_succ' (V b o), mul_apply_eq_comp, hv, map_add, map_add]
    cases j with
    | zero =>
      rw [pow_zero, one_apply_eq_self, one_apply_eq_self, defect_create, zero_add, walk_zero]
      simpa only [pow_one] using ih 1
    | succ j =>
      rw [← mul_apply_eq_comp (freePop b o ^ (j + 1)) (freePop b o), ← pow_succ,
        pow_succ (freePop b o) j, mul_apply_eq_comp, freePop_create, ih, ih, walk_succ,
        add_smul]

theorem wandering_polynomial {x : Words I E} (hx : freePop b o x = 0) (p : ℝ[X]) :
    defect b o (aeval (V b o) p x) = ⟪vacuum, aeval semicircleOp p vacuum⟫ • x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, add_apply, map_add, hp, hq, map_add, add_apply, inner_add_right, add_smul]
  | monomial n a =>
    have h := wandering_walk b o hx n 0
    rw [pow_zero, one_apply_eq_self] at h
    simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, mul_apply_eq_comp,
      smul_apply, one_apply_eq_self, map_smul, h, real_inner_smul_right, vacuum_inner, smul_smul]

/-- Every head vector sees the same semicircle law. -/
theorem free_polynomial (v : E) (p : ℝ[X]) :
    aeval (V b o) p (root v) [] =
      (∫ t in (-2 : ℝ)..2, Quartet.semicircleDensity t * p.eval t) • v := by
  have h := wandering_polynomial b o (freePop_root b o v) p
  rw [← defect_nil b o, h, semicircle_polynomial]
  change (∫ t in (-2 : ℝ)..2, Quartet.semicircleDensity t * p.eval t) •
    root (I := I) v [] = _
  rw [root_nil]

/-- Nonempty alternating products. The index records whether the leftmost factor
comes from the semicircular algebra. Each factor is centered in the vacuum state. -/
inductive Alternating : Bool → (Words I E →L[ℝ] Words I E) → Prop
  | head (a : E →L[ℝ] E) (ha : ⟪b o, a (b o)⟫ = 0) :
      Alternating false (lift I a)
  | semi (p : ℝ[X]) (hp : ⟪vacuum, aeval semicircleOp p vacuum⟫ = 0) :
      Alternating true (aeval (V b o) p)
  | head_mul (a : E →L[ℝ] E) (ha : ⟪b o, a (b o)⟫ = 0)
      {T} (h : Alternating true T) : Alternating false (lift I a * T)
  | semi_mul (p : ℝ[X]) (hp : ⟪vacuum, aeval semicircleOp p vacuum⟫ = 0)
      {T} (h : Alternating false T) : Alternating true (aeval (V b o) p * T)

private def side : Bool → Words I E → Prop
  | true, x => defect b o x = 0
  | false, x => freePop b o x = 0 ∧ ⟪b o, x []⟫ = 0

private theorem semi_side (p : ℝ[X]) (hp : ⟪vacuum, aeval semicircleOp p vacuum⟫ = 0)
    {x : Words I E} (hx : freePop b o x = 0) :
    side b o true (aeval (V b o) p x) := by
  change defect b o _ = 0
  rw [wandering_polynomial b o hx, hp, zero_smul]

private theorem alternating_side {s : Bool} {T : Words I E →L[ℝ] Words I E}
    (h : Alternating b o s T) : side b o s (T (root (b o))) := by
  induction h with
  | head a ha =>
    constructor
    · apply free_ext b
      intro i t
      rw [freePop_coord, lift_apply, root_cons, map_zero, inner_zero_right]
      exact (inner_zero_right _).symm
    · rw [lift_apply, root_nil, ha]
  | semi p hp => exact semi_side b o p hp (freePop_root b o _)
  | @head_mul a ha T _ ih =>
    let x := T (root (b o))
    change defect b o x = 0 at ih
    have he : x = freeCreate b o (freePop b o x) := sub_eq_zero.mp ih
    change side b o false (lift I a x)
    rw [he]
    constructor
    · rw [free_covariance, ha, zero_smul]
    · rw [lift_apply, freeCreate_nil, map_zero, inner_zero_right]
  | semi_mul p hp _ ih => exact semi_side b o p hp ih.1

/-- Freeness of the lifted head algebra and the polynomial algebra of `V` for the
pointed vector state. No traciality assumption on the head algebra is needed. -/
theorem free_independent {s : Bool} {T : Words I E →L[ℝ] Words I E}
    (h : Alternating b o s T) : ⟪root (b o), T (root (b o))⟫ = 0 := by
  rw [root_inner]
  have hs := alternating_side b o h
  cases s with
  | false => exact hs.2
  | true =>
    change defect b o _ = 0 at hs
    rw [← defect_nil b o, hs]
    exact inner_zero_right _


end Paley.FreeProb.Fock
