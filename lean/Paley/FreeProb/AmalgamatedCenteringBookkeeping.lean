/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.FreeProb.QuartetUnconditionalMellin
public import Paley.Mellin.PureMellinLaw
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic

/-!
# Amalgamated Centering Bookkeeping and Row 5 Reduction

Formalizes the exponential-cost amalgamated-freeness centering-and-contraction algorithm from
the manuscript lines 1306–1327 (`Proof of Theorem~\ref{thm:mellin}`),
together with its Chebyshev-II Clebsch–Gordan contraction engine, exact free-model moment
identification, and Row 5 (`0.68634297`) bridge:

* Section 1 (`ChebyshevClebschGordan`): proves the exact Chebyshev-II Clebsch–Gordan product
 identity `chebyshevU_mul_eq_sum`, its evaluation at `1` (`chebyshevU_cg_weight_sum`), the
 convex-combination product expansion of the normalized symmetric two-variable basis
 `Φ_{a,b}(x, y) = (U_a(x/2) U_b(y/2) + U_b(x/2) U_a(y/2)) / (2 (a + 1) (b + 1))`
 (`symChebMulTerms`), the `2 ^ k` expansion of `((x + y) / 2) ^ k` (`halfSumPowTerms`), and
 identification of its `(0, 0)` coefficient with `Quartet.semicircleSumEvenMoment`.
* Section 2 (`AmalgamatedCenteringEngine`): formalizes abstract two-sided algebras over a
 commutative base (`AmalgAlgebra`), proves the exact 2-term and 5-term (`paper.tex:1320`)
 centered-product identities, defines contractive symbolic two-sided systems
 (`SymbolicAmalgSystem`) and their realizations, builds the symbolic raw-word expansion
 (`expandRaw`, cost `≤ 2 ^ r`) and cyclic centering-contraction engine (`contractCentered`,
 cost `≤ 5 ^ n`; `reduceRawWord`, cost `≤ 10 ^ r`), and proves the amalgamated trace
 comparison theorems `abs_trace_sub_model_le_of_centering` and
 `abs_trace_sub_model_le_of_marginal_and_alt`.
* Section 3 (`QuartetRow5Bridge`): proves Laurent power-series coefficient uniqueness at
 infinity (`eq_of_tsum_inv_pow_eventually_eq`), identifies the compressed amalgamated free
 product power traces with `QuartetFreeMoments.quartetFreeMoment`
 (`quartetFreeMoment_eq_amalgModel_trace`), and delivers the unconditional Row 5 (`0.68634297`)
 bridge `paleyCliqueConst_lt_c68634297_of_amalgamated_centering`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.FreeProb.AmalgamatedCentering

open MeasureTheory Filter Set
open scoped Matrix Topology

/-! ## Common helpers for formal real linear combinations -/

section FormalCombinations

/-- Sum of absolute coefficients `∑ |c|` of a formal real linear combination. -/
def l1Weight {α : Type*} (L : List (ℝ × α)) : ℝ :=
  (L.map fun t => |t.1|).sum

/-- Scale every coefficient of a formal real linear combination by `r`. -/
def scaleCombo {α : Type*} (r : ℝ) (L : List (ℝ × α)) : List (ℝ × α) :=
  L.map fun t => (r * t.1, t.2)

/-- Monadic composition of formal real linear combinations. -/
def bindCombo {α β : Type*} (L : List (ℝ × α)) (f : α → List (ℝ × β)) : List (ℝ × β) :=
  L.flatMap fun t => scaleCombo t.1 (f t.2)

/-- Evaluate a formal real linear combination in an `ℝ`-module. -/
def evalLin {α A : Type*} [AddCommMonoid A] [Module ℝ A]
    (f : α → A) (L : List (ℝ × α)) : A :=
  (L.map fun t => t.1 • f t.2).sum

@[simp] theorem l1Weight_nil {α : Type*} : l1Weight ([] : List (ℝ × α)) = 0 := rfl

@[simp] theorem l1Weight_cons {α : Type*} (t : ℝ × α) (L : List (ℝ × α)) :
    l1Weight (t :: L) = |t.1| + l1Weight L := rfl

theorem l1Weight_append {α : Type*} (L₁ L₂ : List (ℝ × α)) :
    l1Weight (L₁ ++ L₂) = l1Weight L₁ + l1Weight L₂ := by
  simp only [l1Weight, List.map_append, List.sum_append]

theorem l1Weight_nonneg {α : Type*} (L : List (ℝ × α)) : 0 ≤ l1Weight L := by
  induction L with
  | nil => simp
  | cons t ts ih =>
    rw [l1Weight_cons]
    exact add_nonneg (abs_nonneg _) ih

theorem l1Weight_scaleCombo {α : Type*} (r : ℝ) (L : List (ℝ × α)) :
    l1Weight (scaleCombo r L) = |r| * l1Weight L := by
  induction L with
  | nil => simp [scaleCombo]
  | cons t ts ih =>
    simp only [scaleCombo, List.map_cons, l1Weight_cons, abs_mul, mul_add]
    exact congrArg (|r| * |t.1| + ·) ih

theorem l1Weight_flatMap_le {α β : Type*} (L : List (ℝ × α))
    (f : ℝ × α → List (ℝ × β)) (B : ℝ)
    (hf : ∀ t ∈ L, l1Weight (f t) ≤ |t.1| * B) :
    l1Weight (L.flatMap f) ≤ l1Weight L * B := by
  induction L with
  | nil => simp
  | cons t ts ih =>
    rw [List.flatMap_cons, l1Weight_append, l1Weight_cons, add_mul]
    exact add_le_add (hf t (by simp)) (ih fun x hx => hf x (by simp [hx]))

theorem l1Weight_bindCombo_le {α β : Type*} (L : List (ℝ × α))
    (f : α → List (ℝ × β)) (B : ℝ)
    (hf : ∀ t ∈ L, l1Weight (f t.2) ≤ B) :
    l1Weight (bindCombo L f) ≤ l1Weight L * B := by
  refine l1Weight_flatMap_le L (fun t => scaleCombo t.1 (f t.2)) B fun t ht => ?_
  rw [l1Weight_scaleCombo]
  exact mul_le_mul_of_nonneg_left (hf t ht) (abs_nonneg _)

theorem mem_scaleCombo {α : Type*} {r : ℝ} {L : List (ℝ × α)} {u : ℝ × α} :
    u ∈ scaleCombo r L ↔ ∃ t ∈ L, (r * t.1, t.2) = u := by
  simp [scaleCombo]

theorem mem_bindCombo {α β : Type*} {L : List (ℝ × α)} {f : α → List (ℝ × β)} {u : ℝ × β} :
    u ∈ bindCombo L f ↔ ∃ t ∈ L, ∃ v ∈ f t.2, (t.1 * v.1, v.2) = u := by
  simp [bindCombo, scaleCombo]

@[simp] theorem evalLin_nil {α A : Type*} [AddCommMonoid A] [Module ℝ A] (f : α → A) :
    evalLin f [] = 0 := rfl

@[simp] theorem evalLin_cons {α A : Type*} [AddCommMonoid A] [Module ℝ A]
    (f : α → A) (t : ℝ × α) (L : List (ℝ × α)) :
    evalLin f (t :: L) = t.1 • f t.2 + evalLin f L := rfl

theorem evalLin_append {α A : Type*} [AddCommMonoid A] [Module ℝ A]
    (f : α → A) (L₁ L₂ : List (ℝ × α)) :
    evalLin f (L₁ ++ L₂) = evalLin f L₁ + evalLin f L₂ := by
  simp only [evalLin, List.map_append, List.sum_append]

theorem evalLin_scaleCombo {α A : Type*} [AddCommMonoid A] [Module ℝ A]
    (f : α → A) (r : ℝ) (L : List (ℝ × α)) :
    evalLin f (scaleCombo r L) = r • evalLin f L := by
  induction L with
  | nil => simp [scaleCombo]
  | cons t ts ih =>
    simp only [scaleCombo, List.map_cons, evalLin_cons, smul_add, smul_smul]
    exact congrArg ((r * t.1) • f t.2 + ·) ih

theorem evalLin_bindCombo {α β A : Type*} [AddCommMonoid A] [Module ℝ A]
    (g : β → A) (L : List (ℝ × α)) (f : α → List (ℝ × β)) :
    evalLin g (bindCombo L f) = evalLin (fun a => evalLin g (f a)) L := by
  induction L with
  | nil => simp [bindCombo]
  | cons t ts ih =>
    rw [bindCombo, List.flatMap_cons, evalLin_append, evalLin_scaleCombo, evalLin_cons]
    exact congrArg (t.1 • evalLin g (f t.2) + ·) ih

theorem evalLin_congr {α A : Type*} [AddCommMonoid A] [Module ℝ A]
    {f g : α → A} {L : List (ℝ × α)} (h : ∀ t ∈ L, f t.2 = g t.2) :
    evalLin f L = evalLin g L := by
  induction L with
  | nil => rfl
  | cons t ts ih =>
    rw [evalLin_cons, evalLin_cons, h t (by simp), ih fun x hx => h x (by simp [hx])]

theorem evalLin_sub {α A : Type*} [AddCommGroup A] [Module ℝ A]
    (f g : α → A) (L : List (ℝ × α)) :
    evalLin (fun a => f a - g a) L = evalLin f L - evalLin g L := by
  induction L with
  | nil => simp
  | cons t ts ih =>
    rw [evalLin_cons, evalLin_cons, evalLin_cons, smul_sub, ih]
    abel

theorem evalLin_mul_left {α A : Type*} [Ring A] [Algebra ℝ A]
    (x : A) (f : α → A) (L : List (ℝ × α)) :
    x * evalLin f L = evalLin (fun a => x * f a) L := by
  induction L with
  | nil => simp
  | cons t ts ih =>
    rw [evalLin_cons, evalLin_cons, mul_add, mul_smul_comm, ih]

theorem evalLin_mul_right {α A : Type*} [Ring A] [Algebra ℝ A]
    (f : α → A) (L : List (ℝ × α)) (x : A) :
    evalLin f L * x = evalLin (fun a => f a * x) L := by
  induction L with
  | nil => simp
  | cons t ts ih =>
    rw [evalLin_cons, evalLin_cons, add_mul, smul_mul_assoc, ih]

theorem map_evalLin {α A B : Type*} [AddCommMonoid A] [AddCommMonoid B]
    [Module ℝ A] [Module ℝ B] (φ : A →ₗ[ℝ] B) (f : α → A) (L : List (ℝ × α)) :
    φ (evalLin f L) = evalLin (fun a => φ (f a)) L := by
  induction L with
  | nil => simp
  | cons t ts ih =>
    rw [evalLin_cons, evalLin_cons, map_add, map_smul, ih]

theorem evalLin_real_eq_sum {α : Type*} (f : α → ℝ) (L : List (ℝ × α)) :
    evalLin f L = (L.map fun t => t.1 * f t.2).sum := by
  induction L with
  | nil => rfl
  | cons t ts ih =>
    rw [evalLin_cons, List.map_cons, List.sum_cons, smul_eq_mul, ih]

theorem abs_sum_weighted_le {α : Type*} (L : List (ℝ × α)) (v : α → ℝ) {M : ℝ}
    (hv : ∀ t ∈ L, |v t.2| ≤ M) :
    |(L.map fun t => t.1 * v t.2).sum| ≤ l1Weight L * M := by
  induction L with
  | nil => simp
  | cons t ts ih =>
    rw [List.map_cons, List.sum_cons, l1Weight_cons, add_mul]
    have h1 : |t.1 * v t.2| ≤ |t.1| * M := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hv t (by simp)) (abs_nonneg _)
    have h2 : |(ts.map fun x => x.1 * v x.2).sum| ≤ l1Weight ts * M :=
      ih fun x hx => hv x (by simp [hx])
    exact (abs_add_le _ _).trans (add_le_add h1 h2)

private lemma sum_map_range_eq_finset {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton, Finset.sum_range_succ, ih]

private lemma sum_map_flatMap {α β M : Type*} [AddCommMonoid M]
    (L : List α) (f : α → List β) (g : β → M) :
    ((L.flatMap f).map g).sum = (L.map fun a => ((f a).map g).sum).sum := by
  induction L with
  | nil => simp
  | cons a as ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih]

end FormalCombinations

/-! ## Section 1: Normalized Chebyshev-II Clebsch–Gordan contraction (`paper.tex:1309-1313`) -/

section ChebyshevClebschGordan

private lemma two_X_mul_chebyshevU {k : ℕ} (hk : 1 ≤ k) :
    2 * Polynomial.X * Polynomial.Chebyshev.U ℝ (k : ℤ) =
      Polynomial.Chebyshev.U ℝ ((k + 1 : ℕ) : ℤ) +
        Polynomial.Chebyshev.U ℝ ((k - 1 : ℕ) : ℤ) := by
  cases k with
  | zero => omega
  | succ m =>
    have hrec := Polynomial.Chebyshev.U_add_two ℝ (m : ℤ)
    have h1 : (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) := by push_cast; ring
    have h2 : (m : ℤ) + 2 = ((m + 1 + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [h1, h2] at hrec
    rw [Nat.add_sub_cancel]
    linear_combination -hrec

private lemma chebyshevU_mul_eq_sum_of_le :
    ∀ a b : ℕ, a ≤ b →
      Polynomial.Chebyshev.U ℝ (a : ℤ) * Polynomial.Chebyshev.U ℝ (b : ℤ) =
        ∑ i ∈ Finset.range (a + 1),
          Polynomial.Chebyshev.U ℝ ((a + b - 2 * i : ℕ) : ℤ) := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro b hab
    match a with
    | 0 =>
      simp [Polynomial.Chebyshev.U_zero]
    | 1 =>
      rw [Nat.cast_one, Polynomial.Chebyshev.U_one, two_X_mul_chebyshevU hab,
        Finset.sum_range_succ, Finset.sum_range_one]
      have h0 : 1 + b - 2 * 0 = b + 1 := by omega
      have h1 : 1 + b - 2 * 1 = b - 1 := by omega
      rw [h0, h1]
    | k + 2 =>
      have hrec : Polynomial.Chebyshev.U ℝ ((k + 2 : ℕ) : ℤ) =
          2 * Polynomial.X * Polynomial.Chebyshev.U ℝ ((k + 1 : ℕ) : ℤ) -
            Polynomial.Chebyshev.U ℝ (k : ℤ) := by
        have h := Polynomial.Chebyshev.U_add_two ℝ (k : ℤ)
        have h1 : (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) := by push_cast; ring
        have h2 : (k : ℤ) + 2 = ((k + 2 : ℕ) : ℤ) := by push_cast; ring
        rwa [h1, h2] at h
      rw [hrec, sub_mul, mul_assoc,
        ih (k + 1) (by omega) b (by omega),
        ih k (by omega) b (by omega),
        Finset.mul_sum]
      have hstep : ∀ i ∈ Finset.range (k + 2),
          2 * Polynomial.X * Polynomial.Chebyshev.U ℝ ((k + 1 + b - 2 * i : ℕ) : ℤ) =
            Polynomial.Chebyshev.U ℝ ((k + 2 + b - 2 * i : ℕ) : ℤ) +
              Polynomial.Chebyshev.U ℝ ((k + b - 2 * i : ℕ) : ℤ) := by
        intro i hi
        have hi' : i < k + 2 := Finset.mem_range.mp hi
        have hk : 1 ≤ k + 1 + b - 2 * i := by omega
        rw [two_X_mul_chebyshevU hk]
        have h1 : k + 1 + b - 2 * i + 1 = k + 2 + b - 2 * i := by omega
        have h2 : k + 1 + b - 2 * i - 1 = k + b - 2 * i := by omega
        rw [h1, h2]
      rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib,
        Finset.sum_range_succ
          (fun i => Polynomial.Chebyshev.U ℝ ((k + b - 2 * i : ℕ) : ℤ)) (k + 1)]
      have hlast : k + b - 2 * (k + 1) = k + 2 + b - 2 * (k + 2) := by omega
      rw [hlast, Finset.sum_range_succ
        (fun i => Polynomial.Chebyshev.U ℝ ((k + 2 + b - 2 * i : ℕ) : ℤ)) (k + 2)]
      abel

/-- Exact Clebsch–Gordan product identity for Chebyshev polynomials of the second kind:
`U_a * U_b = ∑_{i=0}^{min(a,b)} U_{a + b - 2i}`. -/
theorem chebyshevU_mul_eq_sum (a b : ℕ) :
    Polynomial.Chebyshev.U ℝ (a : ℤ) * Polynomial.Chebyshev.U ℝ (b : ℤ) =
      ∑ i ∈ Finset.range (min a b + 1),
        Polynomial.Chebyshev.U ℝ ((a + b - 2 * i : ℕ) : ℤ) := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab]
    exact chebyshevU_mul_eq_sum_of_le a b hab
  · rw [min_eq_right hba, mul_comm, chebyshevU_mul_eq_sum_of_le b a hba]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [add_comm b a]

/-- Evaluation of Chebyshev-II polynomials at `1`: `U_n(1) = n + 1`. -/
theorem chebyshevU_eval_one (n : ℕ) :
    (Polynomial.Chebyshev.U ℝ (n : ℤ)).eval 1 = (n + 1 : ℝ) := by
  simp

/-- Normalized Clebsch–Gordan weight `(a + b - 2i + 1) / ((a + 1)(b + 1))`. -/
def cgWeight (a b i : ℕ) : ℝ :=
  (((a + b - 2 * i : ℕ) : ℝ) + 1) / (((a : ℝ) + 1) * ((b : ℝ) + 1))

theorem cgWeight_nonneg (a b i : ℕ) : 0 ≤ cgWeight a b i := by
  unfold cgWeight
  positivity

/-- Exact Clebsch–Gordan weight normalization:
`∑_{i=0}^{min(a,b)} (a + b - 2i + 1) / ((a + 1)(b + 1)) = 1`. -/
theorem chebyshevU_cg_weight_sum (a b : ℕ) :
    ∑ i ∈ Finset.range (min a b + 1), cgWeight a b i = 1 := by
  have h := congrArg (Polynomial.eval (1 : ℝ)) (chebyshevU_mul_eq_sum a b)
  rw [Polynomial.eval_mul, Polynomial.eval_finsetSum,
    chebyshevU_eval_one a, chebyshevU_eval_one b] at h
  have hsum : ∑ i ∈ Finset.range (min a b + 1), (((a + b - 2 * i : ℕ) : ℝ) + 1) =
      ((a : ℝ) + 1) * ((b : ℝ) + 1) := by
    rw [h]
    refine Finset.sum_congr rfl fun i _ => (chebyshevU_eval_one _).symm
  unfold cgWeight
  rw [← Finset.sum_div, hsum, div_self (by positivity)]

/-- Real-subtraction form of the Clebsch–Gordan weight normalization. -/
theorem chebyshevU_cg_weight_sum_real (a b : ℕ) :
    ∑ i ∈ Finset.range (min a b + 1),
      (((a : ℝ) + (b : ℝ) - 2 * (i : ℝ) + 1) / (((a : ℝ) + 1) * ((b : ℝ) + 1))) = 1 := by
  calc ∑ i ∈ Finset.range (min a b + 1),
          (((a : ℝ) + (b : ℝ) - 2 * (i : ℝ) + 1) / (((a : ℝ) + 1) * ((b : ℝ) + 1)))
      = ∑ i ∈ Finset.range (min a b + 1), cgWeight a b i := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' : i < min a b + 1 := Finset.mem_range.mp hi
        have hle : 2 * i ≤ a + b := by omega
        unfold cgWeight
        rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    _ = 1 := chebyshevU_cg_weight_sum a b

/-- Rescaled Chebyshev-II polynomial `U_n(x / 2)`. -/
def chebUHalf (n : ℕ) (x : ℝ) : ℝ :=
  (Polynomial.Chebyshev.U ℝ (n : ℤ)).eval (x / 2)

theorem continuous_chebUHalf (n : ℕ) : Continuous (chebUHalf n) :=
  (Polynomial.Chebyshev.U ℝ (n : ℤ)).continuous.comp (continuous_id.div_const 2)

theorem chebUHalf_mul_eq_sum (a b : ℕ) (x : ℝ) :
    chebUHalf a x * chebUHalf b x =
      ∑ i ∈ Finset.range (min a b + 1), chebUHalf (a + b - 2 * i) x := by
  have h := congrArg (Polynomial.eval (x / 2)) (chebyshevU_mul_eq_sum a b)
  simpa only [chebUHalf, Polynomial.eval_mul, Polynomial.eval_finsetSum] using h

/-- Canonical ordered degree pair `(a, b)` with `a ≤ b` indexing `Φ_{a,b}`. -/
abbrev SymPair := {p : ℕ × ℕ // p.1 ≤ p.2}

/-- Canonicalize an unordered pair of Chebyshev degrees to `SymPair`. -/
def canonPair (a b : ℕ) : SymPair := ⟨(min a b, max a b), min_le_max⟩

/-- Total degree of a `SymPair`. -/
def SymPair.deg (p : SymPair) : ℕ := p.val.1 + p.val.2

theorem canonPair_deg (a b : ℕ) : (canonPair a b).deg = a + b := by
  simp only [SymPair.deg, canonPair]
  exact min_add_max a b

/-- Normalized symmetric two-variable Chebyshev-II basis element (`paper.tex:1310`):
`Φ_{a,b}(x, y) = (U_a(x / 2) U_b(y / 2) + U_b(x / 2) U_a(y / 2)) / (2 (a + 1) (b + 1))`. -/
def symChebBasis (a b : ℕ) (x y : ℝ) : ℝ :=
  (chebUHalf a x * chebUHalf b y + chebUHalf b x * chebUHalf a y) /
    (2 * (((a : ℝ) + 1) * ((b : ℝ) + 1)))

theorem symChebBasis_symm (a b : ℕ) (x y : ℝ) :
    symChebBasis a b x y = symChebBasis b a x y := by
  unfold symChebBasis
  ring

theorem symChebBasis_canonPair (a b : ℕ) (x y : ℝ) :
    symChebBasis (canonPair a b).val.1 (canonPair a b).val.2 x y = symChebBasis a b x y := by
  dsimp only [canonPair]
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, symChebBasis_symm]

theorem symChebBasis_zero_zero (x y : ℝ) : symChebBasis 0 0 x y = 1 := by
  simp only [symChebBasis, chebUHalf, Nat.cast_zero, Polynomial.Chebyshev.U_zero,
    Polynomial.eval_one]
  norm_num

/-- Explicit representation of `(h₀ + h₁) / 2` as `2 * Φ_{1, 0}(h₀, h₁)`. -/
theorem half_add_eq_two_mul_symChebBasis (x y : ℝ) :
    (x + y) / 2 = 2 * symChebBasis 1 0 x y := by
  simp only [symChebBasis, chebUHalf, Nat.cast_one, Nat.cast_zero, Polynomial.Chebyshev.U_one,
    Polynomial.Chebyshev.U_zero, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
    Polynomial.eval_one]
  ring

/-- Half of the Clebsch–Gordan expansion of `Φ_{a₁, b₁} * Φ_{a₂, b₂}` from one pairing. -/
def cgPairList (a₁ a₂ b₁ b₂ : ℕ) : List (ℝ × (ℕ × ℕ)) :=
  (List.range (min a₁ a₂ + 1)).flatMap fun i =>
    (List.range (min b₁ b₂ + 1)).map fun j =>
      ((1 / 2 : ℝ) * cgWeight a₁ a₂ i * cgWeight b₁ b₂ j,
        (a₁ + a₂ - 2 * i, b₁ + b₂ - 2 * j))

/-- Full convex-combination product expansion of `Φ_{p.1, p.2} * Φ_{q.1, q.2}`. -/
def symChebMulTerms (p q : ℕ × ℕ) : List (ℝ × (ℕ × ℕ)) :=
  cgPairList p.1 q.1 p.2 q.2 ++ cgPairList p.1 q.2 p.2 q.1

/-- Evaluate a formal linear combination of `Φ_{a, b}` at `(x, y)`. -/
def evalSymChebCombo (L : List (ℝ × (ℕ × ℕ))) (x y : ℝ) : ℝ :=
  (L.map fun t => t.1 * symChebBasis t.2.1 t.2.2 x y).sum

private lemma cgPairList_nonneg (a₁ a₂ b₁ b₂ : ℕ) :
    ∀ t ∈ cgPairList a₁ a₂ b₁ b₂, 0 ≤ t.1 := by
  intro t ht
  simp only [cgPairList, List.mem_flatMap, List.mem_map] at ht
  rcases ht with ⟨i, _, j, _, rfl⟩
  exact mul_nonneg (mul_nonneg (by norm_num) (cgWeight_nonneg _ _ _)) (cgWeight_nonneg _ _ _)

private lemma cgPairList_sum_weights (a₁ a₂ b₁ b₂ : ℕ) :
    ((cgPairList a₁ a₂ b₁ b₂).map Prod.fst).sum = 1 / 2 := by
  unfold cgPairList
  rw [sum_map_flatMap, sum_map_range_eq_finset]
  have hinner : ∀ i : ℕ,
      (((List.range (min b₁ b₂ + 1)).map fun j =>
          ((1 / 2 : ℝ) * cgWeight a₁ a₂ i * cgWeight b₁ b₂ j,
            (a₁ + a₂ - 2 * i, b₁ + b₂ - 2 * j))).map Prod.fst).sum =
        (1 / 2 : ℝ) * cgWeight a₁ a₂ i := fun i => by
    rw [List.map_map, sum_map_range_eq_finset]
    change ∑ j ∈ Finset.range (min b₁ b₂ + 1),
        ((1 / 2 : ℝ) * cgWeight a₁ a₂ i) * cgWeight b₁ b₂ j = _
    rw [← Finset.mul_sum, chebyshevU_cg_weight_sum, mul_one]
  simp_rw [hinner, ← Finset.mul_sum, chebyshevU_cg_weight_sum, mul_one]

private lemma cgPairList_deg_le (a₁ a₂ b₁ b₂ : ℕ) :
    ∀ t ∈ cgPairList a₁ a₂ b₁ b₂, t.2.1 + t.2.2 ≤ a₁ + a₂ + b₁ + b₂ := by
  intro t ht
  simp only [cgPairList, List.mem_flatMap, List.mem_map] at ht
  rcases ht with ⟨i, _, j, _, rfl⟩
  dsimp only
  omega

private lemma cgPairList_eval (a₁ a₂ b₁ b₂ : ℕ) (x y : ℝ) :
    evalSymChebCombo (cgPairList a₁ a₂ b₁ b₂) x y =
      ((chebUHalf a₁ x * chebUHalf a₂ x) * (chebUHalf b₁ y * chebUHalf b₂ y) +
        (chebUHalf b₁ x * chebUHalf b₂ x) * (chebUHalf a₁ y * chebUHalf a₂ y)) /
        (4 * (((a₁ : ℝ) + 1) * ((a₂ : ℝ) + 1) * ((b₁ : ℝ) + 1) * ((b₂ : ℝ) + 1))) := by
  unfold evalSymChebCombo cgPairList
  rw [sum_map_flatMap, sum_map_range_eq_finset]
  set D : ℝ := 4 * (((a₁ : ℝ) + 1) * ((a₂ : ℝ) + 1) * ((b₁ : ℝ) + 1) * ((b₂ : ℝ) + 1))
  have hterm : ∀ i j : ℕ,
      (1 / 2 : ℝ) * cgWeight a₁ a₂ i * cgWeight b₁ b₂ j *
          symChebBasis (a₁ + a₂ - 2 * i) (b₁ + b₂ - 2 * j) x y =
        (chebUHalf (a₁ + a₂ - 2 * i) x * chebUHalf (b₁ + b₂ - 2 * j) y +
          chebUHalf (b₁ + b₂ - 2 * j) x * chebUHalf (a₁ + a₂ - 2 * i) y) / D := fun i j => by
    unfold cgWeight symChebBasis
    have ha' : (((a₁ + a₂ - 2 * i : ℕ) : ℝ) + 1) ≠ 0 := by positivity
    have hb' : (((b₁ + b₂ - 2 * j : ℕ) : ℝ) + 1) ≠ 0 := by positivity
    have ha1 : ((a₁ : ℝ) + 1) ≠ 0 := by positivity
    have ha2 : ((a₂ : ℝ) + 1) ≠ 0 := by positivity
    have hb1 : ((b₁ : ℝ) + 1) ≠ 0 := by positivity
    have hb2 : ((b₂ : ℝ) + 1) ≠ 0 := by positivity
    dsimp only [D]
    field_simp [ha', hb', ha1, ha2, hb1, hb2]
    ring
  have hinner : ∀ i : ℕ,
      (((List.range (min b₁ b₂ + 1)).map fun j =>
          ((1 / 2 : ℝ) * cgWeight a₁ a₂ i * cgWeight b₁ b₂ j,
            (a₁ + a₂ - 2 * i, b₁ + b₂ - 2 * j))).map
          fun t => t.1 * symChebBasis t.2.1 t.2.2 x y).sum =
        (chebUHalf (a₁ + a₂ - 2 * i) x * (chebUHalf b₁ y * chebUHalf b₂ y) +
          (chebUHalf b₁ x * chebUHalf b₂ x) * chebUHalf (a₁ + a₂ - 2 * i) y) / D := fun i => by
    rw [List.map_map, sum_map_range_eq_finset]
    change ∑ j ∈ Finset.range (min b₁ b₂ + 1),
        (1 / 2 : ℝ) * cgWeight a₁ a₂ i * cgWeight b₁ b₂ j *
          symChebBasis (a₁ + a₂ - 2 * i) (b₁ + b₂ - 2 * j) x y = _
    simp_rw [hterm i, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, ← chebUHalf_mul_eq_sum]
  simp_rw [hinner, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    ← chebUHalf_mul_eq_sum]

/-- Every weight in `symChebMulTerms p q` is nonnegative. -/
theorem symChebMulTerms_nonneg (p q : ℕ × ℕ) : ∀ t ∈ symChebMulTerms p q, 0 ≤ t.1 := by
  intro t ht
  rw [symChebMulTerms, List.mem_append] at ht
  rcases ht with h | h
  · exact cgPairList_nonneg _ _ _ _ t h
  · exact cgPairList_nonneg _ _ _ _ t h

/-- The Clebsch–Gordan product weights of `Φ_{p.1, p.2} * Φ_{q.1, q.2}` sum to `1`. -/
theorem symChebMulTerms_sum_weights (p q : ℕ × ℕ) :
    ((symChebMulTerms p q).map Prod.fst).sum = 1 := by
  rw [symChebMulTerms, List.map_append, List.sum_append,
    cgPairList_sum_weights, cgPairList_sum_weights]
  norm_num

/-- The `ℓ¹` norm of the Clebsch–Gordan product expansion of `Φ_{p} * Φ_{q}` equals `1`. -/
theorem symChebMulTerms_l1 (p q : ℕ × ℕ) : l1Weight (symChebMulTerms p q) = 1 := by
  have h : ((symChebMulTerms p q).map fun t => |t.1|) = (symChebMulTerms p q).map Prod.fst :=
    List.map_congr_left fun t ht => abs_of_nonneg (symChebMulTerms_nonneg p q t ht)
  rw [l1Weight, h, symChebMulTerms_sum_weights]

/-- Multiplication of normalized Chebyshev basis elements does not increase total degree. -/
theorem symChebMulTerms_deg_le (p q : ℕ × ℕ) :
    ∀ t ∈ symChebMulTerms p q, t.2.1 + t.2.2 ≤ (p.1 + p.2) + (q.1 + q.2) := by
  intro t ht
  rw [symChebMulTerms, List.mem_append] at ht
  rcases ht with h | h
  · have := cgPairList_deg_le p.1 q.1 p.2 q.2 t h; omega
  · have := cgPairList_deg_le p.1 q.2 p.2 q.1 t h; omega

/-- Exact convex-combination product identity for `Φ_{a₁, b₁} * Φ_{a₂, b₂}`. -/
theorem symChebMulTerms_eval (p q : ℕ × ℕ) (x y : ℝ) :
    evalSymChebCombo (symChebMulTerms p q) x y =
      symChebBasis p.1 p.2 x y * symChebBasis q.1 q.2 x y := by
  rw [symChebMulTerms]
  change ((cgPairList p.1 q.1 p.2 q.2 ++ cgPairList p.1 q.2 p.2 q.1).map
      fun t => t.1 * symChebBasis t.2.1 t.2.2 x y).sum = _
  rw [List.map_append, List.sum_append]
  change evalSymChebCombo (cgPairList p.1 q.1 p.2 q.2) x y +
      evalSymChebCombo (cgPairList p.1 q.2 p.2 q.1) x y = _
  rw [cgPairList_eval, cgPairList_eval, symChebBasis, symChebBasis]
  have hp1 : ((p.1 : ℝ) + 1) ≠ 0 := by positivity
  have hp2 : ((p.2 : ℝ) + 1) ≠ 0 := by positivity
  have hq1 : ((q.1 : ℝ) + 1) ≠ 0 := by positivity
  have hq2 : ((q.2 : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hp1, hp2, hq1, hq2]
  ring

/-- Recursive expansion of `((h₀ + h₁) / 2) ^ k` in the normalized basis `Φ_{a, b}`. -/
def halfSumPowTerms : ℕ → List (ℝ × (ℕ × ℕ))
  | 0 => [(1, (0, 0))]
  | k + 1 => bindCombo (halfSumPowTerms k) (fun p => scaleCombo 2 (symChebMulTerms p (1, 0)))

theorem halfSumPowTerms_nonneg (k : ℕ) : ∀ t ∈ halfSumPowTerms k, 0 ≤ t.1 := by
  induction k with
  | zero =>
    intro t ht
    simp only [halfSumPowTerms, List.mem_singleton] at ht
    subst ht
    norm_num
  | succ k ih =>
    intro t ht
    rw [halfSumPowTerms, mem_bindCombo] at ht
    rcases ht with ⟨u, hu, v, hv, rfl⟩
    rw [mem_scaleCombo] at hv
    rcases hv with ⟨w, hw, rfl⟩
    exact mul_nonneg (ih u hu) (mul_nonneg (by norm_num) (symChebMulTerms_nonneg u.2 (1, 0) w hw))

/-- Exact `ℓ¹` norm `2 ^ k` for the `Φ_{a, b}` expansion of `((h₀ + h₁) / 2) ^ k`. -/
theorem halfSumPowTerms_l1 (k : ℕ) : l1Weight (halfSumPowTerms k) ≤ (2 : ℝ) ^ k := by
  induction k with
  | zero =>
    simp [halfSumPowTerms, l1Weight]
  | succ k ih =>
    rw [halfSumPowTerms, pow_succ]
    refine (l1Weight_bindCombo_le _ _ 2 fun t _ => ?_).trans
      (mul_le_mul_of_nonneg_right ih (by norm_num))
    rw [l1Weight_scaleCombo, symChebMulTerms_l1, abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_one]

/-- Degree bound for the `Φ_{a, b}` expansion of `((h₀ + h₁) / 2) ^ k`. -/
theorem halfSumPowTerms_deg_le (k : ℕ) : ∀ t ∈ halfSumPowTerms k, t.2.1 + t.2.2 ≤ k := by
  induction k with
  | zero =>
    intro t ht
    simp only [halfSumPowTerms, List.mem_singleton] at ht
    subst ht
    simp
  | succ k ih =>
    intro t ht
    rw [halfSumPowTerms, mem_bindCombo] at ht
    rcases ht with ⟨u, hu, v, hv, rfl⟩
    rw [mem_scaleCombo] at hv
    rcases hv with ⟨w, hw, rfl⟩
    have h1 := ih u hu
    have h2 := symChebMulTerms_deg_le u.2 (1, 0) w hw
    dsimp only at h2 ⊢
    omega

/-- Exact evaluation of `halfSumPowTerms k` at `(x, y)` equals `((x + y) / 2) ^ k`. -/
theorem halfSumPowTerms_eval (k : ℕ) (x y : ℝ) :
    evalSymChebCombo (halfSumPowTerms k) x y = ((x + y) / 2) ^ k := by
  induction k with
  | zero =>
    simp [halfSumPowTerms, evalSymChebCombo, symChebBasis_zero_zero]
  | succ k ih =>
    rw [halfSumPowTerms, pow_succ, ← ih]
    unfold evalSymChebCombo
    rw [← evalLin_real_eq_sum (fun p : ℕ × ℕ => symChebBasis p.1 p.2 x y), evalLin_bindCombo]
    have hstep : ∀ t ∈ halfSumPowTerms k,
        evalLin (fun p : ℕ × ℕ => symChebBasis p.1 p.2 x y)
            (scaleCombo 2 (symChebMulTerms t.2 (1, 0))) =
          symChebBasis t.2.1 t.2.2 x y * ((x + y) / 2) := fun t _ => by
      rw [evalLin_scaleCombo, smul_eq_mul, evalLin_real_eq_sum]
      change 2 * evalSymChebCombo (symChebMulTerms t.2 (1, 0)) x y = _
      rw [symChebMulTerms_eval, half_add_eq_two_mul_symChebBasis x y]
      ring
    rw [evalLin_congr (g := fun p : ℕ × ℕ => symChebBasis p.1 p.2 x y * ((x + y) / 2)) hstep,
      evalLin_real_eq_sum]
    have hmul : ∀ L : List (ℝ × (ℕ × ℕ)),
        (L.map fun t => t.1 * (symChebBasis t.2.1 t.2.2 x y * ((x + y) / 2))).sum =
          evalSymChebCombo L x y * ((x + y) / 2) := fun L => by
      induction L with
      | nil => simp [evalSymChebCombo]
      | cons t ts iht =>
        simp only [evalSymChebCombo, List.map_cons, List.sum_cons] at iht ⊢
        rw [iht]
        ring
    exact hmul (halfSumPowTerms k)

private lemma integral_semicircle_chebUHalf (m : ℕ) :
    ∫ y in (-2 : ℝ)..2, chebUHalf m y * Quartet.semicircleDensity y =
      if m = 0 then 1 else 0 := by
  have hcongr : ∫ y in (-2 : ℝ)..2, chebUHalf m y * Quartet.semicircleDensity y =
      ∫ y in (-2 : ℝ)..2,
        (Real.sqrt (4 - y ^ 2) / (2 * Real.pi)) *
          (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval (y / 2) := by
    refine intervalIntegral.integral_congr fun y _ => ?_
    rw [chebUHalf, Quartet.semicircleDensity, mul_comm]
  rw [hcongr]
  exact Paley.Mellin.integral_semicircle_chebyshev_U m

private lemma inner_integral_symChebBasis (a b : ℕ) (u : ℝ) :
    ∫ v in (-2 : ℝ)..2, symChebBasis a b u v * Quartet.semicircleDensity v =
      (2 * (((a : ℝ) + 1) * ((b : ℝ) + 1)))⁻¹ *
        (chebUHalf a u * (if b = 0 then 1 else 0) +
          chebUHalf b u * (if a = 0 then 1 else 0)) := by
  set c : ℝ := (2 * (((a : ℝ) + 1) * ((b : ℝ) + 1)))⁻¹
  have hcongr : ∫ v in (-2 : ℝ)..2, symChebBasis a b u v * Quartet.semicircleDensity v =
      ∫ v in (-2 : ℝ)..2,
        c * (chebUHalf a u * (chebUHalf b v * Quartet.semicircleDensity v) +
          chebUHalf b u * (chebUHalf a v * Quartet.semicircleDensity v)) := by
    refine intervalIntegral.integral_congr fun v _ => ?_
    unfold symChebBasis
    dsimp only [c]
    ring
  have hc1 : Continuous fun v => chebUHalf a u * (chebUHalf b v * Quartet.semicircleDensity v) :=
    continuous_const.mul ((continuous_chebUHalf b).mul Quartet.continuous_semicircleDensity)
  have hc2 : Continuous fun v => chebUHalf b u * (chebUHalf a v * Quartet.semicircleDensity v) :=
    continuous_const.mul ((continuous_chebUHalf a).mul Quartet.continuous_semicircleDensity)
  rw [hcongr, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_semicircle_chebUHalf b, integral_semicircle_chebUHalf a]

/-- Orthogonality of `Φ_{a, b}` against two independent standard semicircle laws:
the double integral equals `1` if `(a, b) = (0, 0)` and `0` otherwise. -/
theorem integral_semicircle_symChebBasis (a b : ℕ) :
    ∫ u in (-2 : ℝ)..2,
        (∫ v in (-2 : ℝ)..2, symChebBasis a b u v * Quartet.semicircleDensity v) *
          Quartet.semicircleDensity u =
      if a = 0 ∧ b = 0 then 1 else 0 := by
  set c : ℝ := (2 * (((a : ℝ) + 1) * ((b : ℝ) + 1)))⁻¹
  have hcongr :
      ∫ u in (-2 : ℝ)..2,
          (∫ v in (-2 : ℝ)..2, symChebBasis a b u v * Quartet.semicircleDensity v) *
            Quartet.semicircleDensity u =
        ∫ u in (-2 : ℝ)..2,
          c * (((if b = 0 then (1 : ℝ) else 0) * (chebUHalf a u * Quartet.semicircleDensity u)) +
            ((if a = 0 then (1 : ℝ) else 0) * (chebUHalf b u * Quartet.semicircleDensity u))) := by
    refine intervalIntegral.integral_congr fun u _ => ?_
    rw [inner_integral_symChebBasis a b u]
    ring
  have hc1 : Continuous fun u =>
      (if b = 0 then (1 : ℝ) else 0) * (chebUHalf a u * Quartet.semicircleDensity u) :=
    continuous_const.mul ((continuous_chebUHalf a).mul Quartet.continuous_semicircleDensity)
  have hc2 : Continuous fun u =>
      (if a = 0 then (1 : ℝ) else 0) * (chebUHalf b u * Quartet.semicircleDensity u) :=
    continuous_const.mul ((continuous_chebUHalf b).mul Quartet.continuous_semicircleDensity)
  rw [hcongr, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_semicircle_chebUHalf a, integral_semicircle_chebUHalf b]
  by_cases ha : a = 0 <;> by_cases hb : b = 0
  · subst ha; subst hb
    dsimp only [c]
    norm_num
  · simp [ha, hb]
  · simp [ha, hb]
  · simp [ha, hb]

/-- Constant `(0, 0)` coefficient of a formal `Φ_{a, b}` linear combination. -/
def constCoeff (L : List (ℝ × (ℕ × ℕ))) : ℝ :=
  (L.map fun t => if t.2.1 = 0 ∧ t.2.2 = 0 then t.1 else 0).sum

private lemma continuous_symChebBasis_right (a b : ℕ) (u : ℝ) :
    Continuous fun v => symChebBasis a b u v := by
  unfold symChebBasis
  exact ((continuous_const.mul (continuous_chebUHalf b)).add
    (continuous_const.mul (continuous_chebUHalf a))).div_const _

private lemma continuous_evalSymChebCombo_right (L : List (ℝ × (ℕ × ℕ))) (u : ℝ) :
    Continuous fun v => evalSymChebCombo L u v := by
  induction L with
  | nil => simpa [evalSymChebCombo] using continuous_const
  | cons t ts ih =>
    have h : Continuous fun v =>
        t.1 * symChebBasis t.2.1 t.2.2 u v + evalSymChebCombo ts u v :=
      (continuous_const.mul (continuous_symChebBasis_right t.2.1 t.2.2 u)).add ih
    simpa only [evalSymChebCombo, List.map_cons, List.sum_cons] using h

private lemma continuous_inner_symChebBasis (a b : ℕ) :
    Continuous fun u =>
      ∫ v in (-2 : ℝ)..2, symChebBasis a b u v * Quartet.semicircleDensity v := by
  simp_rw [inner_integral_symChebBasis]
  exact continuous_const.mul
    (((continuous_chebUHalf a).mul continuous_const).add
      ((continuous_chebUHalf b).mul continuous_const))

private lemma continuous_inner_evalSymChebCombo (L : List (ℝ × (ℕ × ℕ))) :
    Continuous fun u =>
      ∫ v in (-2 : ℝ)..2, evalSymChebCombo L u v * Quartet.semicircleDensity v := by
  induction L with
  | nil =>
    have h0 : (fun u =>
        ∫ v in (-2 : ℝ)..2, evalSymChebCombo [] u v * Quartet.semicircleDensity v) =
        fun _ => (0 : ℝ) := by
      funext u
      simp [evalSymChebCombo]
    rw [h0]
    exact continuous_const
  | cons t ts ih =>
    have hsplit : (fun u =>
        ∫ v in (-2 : ℝ)..2, evalSymChebCombo (t :: ts) u v * Quartet.semicircleDensity v) =
        fun u =>
          t.1 * (∫ v in (-2 : ℝ)..2, symChebBasis t.2.1 t.2.2 u v * Quartet.semicircleDensity v) +
            ∫ v in (-2 : ℝ)..2, evalSymChebCombo ts u v * Quartet.semicircleDensity v := by
      funext u
      have hcongr :
          ∫ v in (-2 : ℝ)..2, evalSymChebCombo (t :: ts) u v * Quartet.semicircleDensity v =
            ∫ v in (-2 : ℝ)..2,
              (t.1 * (symChebBasis t.2.1 t.2.2 u v * Quartet.semicircleDensity v) +
                evalSymChebCombo ts u v * Quartet.semicircleDensity v) := by
        refine intervalIntegral.integral_congr fun v _ => ?_
        simp only [evalSymChebCombo, List.map_cons, List.sum_cons]
        ring
      have hc1 : Continuous fun v =>
          t.1 * (symChebBasis t.2.1 t.2.2 u v * Quartet.semicircleDensity v) :=
        continuous_const.mul
          ((continuous_symChebBasis_right _ _ u).mul Quartet.continuous_semicircleDensity)
      have hc2 : Continuous fun v => evalSymChebCombo ts u v * Quartet.semicircleDensity v :=
        (continuous_evalSymChebCombo_right ts u).mul Quartet.continuous_semicircleDensity
      rw [hcongr, intervalIntegral.integral_add (hc1.intervalIntegrable _ _)
        (hc2.intervalIntegrable _ _), intervalIntegral.integral_const_mul]
    rw [hsplit]
    exact (continuous_const.mul (continuous_inner_symChebBasis t.2.1 t.2.2)).add ih

/-- Integrating any formal `Φ_{a, b}` linear combination against two independent semicircle laws
extracts its exact `(0, 0)` coefficient `constCoeff L`. -/
theorem integral_semicircle_evalSymChebCombo (L : List (ℝ × (ℕ × ℕ))) :
    ∫ u in (-2 : ℝ)..2,
        (∫ v in (-2 : ℝ)..2, evalSymChebCombo L u v * Quartet.semicircleDensity v) *
          Quartet.semicircleDensity u =
      constCoeff L := by
  induction L with
  | nil =>
    simp [evalSymChebCombo, constCoeff]
  | cons t ts ih =>
    have hinner : ∀ u : ℝ,
        ∫ v in (-2 : ℝ)..2, evalSymChebCombo (t :: ts) u v * Quartet.semicircleDensity v =
          t.1 * (∫ v in (-2 : ℝ)..2, symChebBasis t.2.1 t.2.2 u v * Quartet.semicircleDensity v) +
            ∫ v in (-2 : ℝ)..2, evalSymChebCombo ts u v * Quartet.semicircleDensity v := fun u => by
      have hcongr :
          ∫ v in (-2 : ℝ)..2, evalSymChebCombo (t :: ts) u v * Quartet.semicircleDensity v =
            ∫ v in (-2 : ℝ)..2,
              (t.1 * (symChebBasis t.2.1 t.2.2 u v * Quartet.semicircleDensity v) +
                evalSymChebCombo ts u v * Quartet.semicircleDensity v) := by
        refine intervalIntegral.integral_congr fun v _ => ?_
        simp only [evalSymChebCombo, List.map_cons, List.sum_cons]
        ring
      have hc1 : Continuous fun v =>
          t.1 * (symChebBasis t.2.1 t.2.2 u v * Quartet.semicircleDensity v) :=
        continuous_const.mul
          ((continuous_symChebBasis_right _ _ u).mul Quartet.continuous_semicircleDensity)
      have hc2 : Continuous fun v => evalSymChebCombo ts u v * Quartet.semicircleDensity v :=
        (continuous_evalSymChebCombo_right ts u).mul Quartet.continuous_semicircleDensity
      rw [hcongr, intervalIntegral.integral_add (hc1.intervalIntegrable _ _)
        (hc2.intervalIntegrable _ _), intervalIntegral.integral_const_mul]
    have houter :
        ∫ u in (-2 : ℝ)..2,
            (∫ v in (-2 : ℝ)..2, evalSymChebCombo (t :: ts) u v * Quartet.semicircleDensity v) *
              Quartet.semicircleDensity u =
          ∫ u in (-2 : ℝ)..2,
            (t.1 * ((∫ v in (-2 : ℝ)..2,
                symChebBasis t.2.1 t.2.2 u v * Quartet.semicircleDensity v) *
                Quartet.semicircleDensity u) +
              (∫ v in (-2 : ℝ)..2, evalSymChebCombo ts u v * Quartet.semicircleDensity v) *
                Quartet.semicircleDensity u) := by
      refine intervalIntegral.integral_congr fun u _ => ?_
      rw [hinner u]
      ring
    have ho1 : Continuous fun u =>
        t.1 * ((∫ v in (-2 : ℝ)..2,
            symChebBasis t.2.1 t.2.2 u v * Quartet.semicircleDensity v) *
          Quartet.semicircleDensity u) :=
      continuous_const.mul
        ((continuous_inner_symChebBasis t.2.1 t.2.2).mul Quartet.continuous_semicircleDensity)
    have ho2 : Continuous fun u =>
        (∫ v in (-2 : ℝ)..2, evalSymChebCombo ts u v * Quartet.semicircleDensity v) *
          Quartet.semicircleDensity u :=
      (continuous_inner_evalSymChebCombo ts).mul Quartet.continuous_semicircleDensity
    rw [houter, intervalIntegral.integral_add (ho1.intervalIntegrable _ _)
      (ho2.intervalIntegrable _ _), intervalIntegral.integral_const_mul,
      integral_semicircle_symChebBasis, ih]
    simp only [constCoeff, List.map_cons, List.sum_cons]
    split_ifs <;> ring

/-- The `(0, 0)` coefficient of `((h₀ + h₁) / 2) ^ (2 * j)` equals `semicircleSumEvenMoment j`. -/
theorem constCoeff_halfSumPowTerms_even (j : ℕ) :
    constCoeff (halfSumPowTerms (2 * j)) = (Quartet.semicircleSumEvenMoment j : ℝ) := by
  rw [← integral_semicircle_evalSymChebCombo]
  have hcongr :
      ∫ u in (-2 : ℝ)..2,
          (∫ v in (-2 : ℝ)..2,
              evalSymChebCombo (halfSumPowTerms (2 * j)) u v * Quartet.semicircleDensity v) *
            Quartet.semicircleDensity u =
        ∫ u in (-2 : ℝ)..2,
          (∫ v in (-2 : ℝ)..2, ((u + v) / 2) ^ (2 * j) * Quartet.semicircleDensity v) *
            Quartet.semicircleDensity u := by
    refine intervalIntegral.integral_congr fun u _ => ?_
    congr 1
    refine intervalIntegral.integral_congr fun v _ => ?_
    rw [halfSumPowTerms_eval]
  rw [hcongr]
  exact Quartet.integral_semicircleSum_even j

/-- The `(0, 0)` coefficient of `((h₀ + h₁) / 2) ^ (2 * j + 1)` vanishes. -/
theorem constCoeff_halfSumPowTerms_odd (j : ℕ) :
    constCoeff (halfSumPowTerms (2 * j + 1)) = 0 := by
  rw [← integral_semicircle_evalSymChebCombo]
  have hcongr :
      ∫ u in (-2 : ℝ)..2,
          (∫ v in (-2 : ℝ)..2,
              evalSymChebCombo (halfSumPowTerms (2 * j + 1)) u v * Quartet.semicircleDensity v) *
            Quartet.semicircleDensity u =
        ∫ u in (-2 : ℝ)..2,
          (∫ v in (-2 : ℝ)..2, ((u + v) / 2) ^ (2 * j + 1) * Quartet.semicircleDensity v) *
            Quartet.semicircleDensity u := by
    refine intervalIntegral.integral_congr fun u _ => ?_
    congr 1
    refine intervalIntegral.integral_congr fun v _ => ?_
    rw [halfSumPowTerms_eval]
  rw [hcongr]
  exact Quartet.integral_semicircleSum_odd j

end ChebyshevClebschGordan

/-! ## Section 2: Abstract amalgamated centering & contraction engine (`paper.tex:1317-1323`) -/

section AmalgamatedCenteringEngine

/-- Side tag distinguishing the deterministic (`det`) and Mellin (`mel`) subalgebras. -/
inductive Side : Type
  | det
  | mel
  deriving DecidableEq, Repr

/-- Opposite-side involution. -/
def Side.other : Side → Side
  | .det => .mel
  | .mel => .det

@[simp] theorem Side.other_other (s : Side) : s.other.other = s := by
  cases s <;> rfl

theorem Side.other_ne (s : Side) : s.other ≠ s := by
  cases s <;> decide

/-- Abstract algebra `A` over a commutative base `B` with a `B`-bimodule idempotent conditional
expectation `E : A →ₗ[ℝ] B` and a state `τB : B →ₗ[ℝ] ℝ`. -/
structure AmalgAlgebra (B A : Type*) [CommRing B] [Ring A] [Algebra ℝ B] [Algebra ℝ A] where
  ι : B →ₐ[ℝ] A
  E : A →ₗ[ℝ] B
  E_ι : ∀ b : B, E (ι b) = b
  E_mul_left : ∀ (b : B) (a : A), E (ι b * a) = b * E a
  E_mul_right : ∀ (a : A) (b : B), E (a * ι b) = E a * b
  τB : B →ₗ[ℝ] ℝ
  τB_one : τB 1 = 1

namespace AmalgAlgebra

variable {B A : Type*} [CommRing B] [Ring A] [Algebra ℝ B] [Algebra ℝ A]
  (M : AmalgAlgebra B A)

/-- Ambient state `τ = τB ∘ E` factoring through the conditional expectation. -/
def τ : A →ₗ[ℝ] ℝ := M.τB.comp M.E

/-- Conditional centering operator `a ↦ a - ι (E a)`. -/
def center (a : A) : A := a - M.ι (M.E a)

theorem τ_one : M.τ 1 = 1 := by
  have h1 : M.ι 1 = 1 := map_one M.ι
  rw [τ, LinearMap.comp_apply, ← h1, M.E_ι, M.τB_one]

theorem E_center (a : A) : M.E (M.center a) = 0 := by
  rw [center, map_sub, M.E_ι, sub_self]

theorem τ_center (a : A) : M.τ (M.center a) = 0 := by
  rw [τ, LinearMap.comp_apply, M.E_center, map_zero]

theorem eq_center_add_base (a : A) : a = M.center a + M.ι (M.E a) := by
  rw [center, sub_add_cancel]

theorem center_mul_left_base (b : B) (a : A) :
    M.ι b * M.center a = M.center (M.ι b * a) := by
  rw [center, center, mul_sub, ← map_mul, M.E_mul_left]

theorem center_mul_right_base (a : A) (b : B) :
    M.center a * M.ι b = M.center (a * M.ι b) := by
  rw [center, center, sub_mul, ← map_mul, M.E_mul_right]

/-- Exact 2-term decomposition of any product `x * y` into its centered and base parts. -/
theorem center_mul_center_two_term (x y : A) :
    x * y = M.center (x * y) + M.ι (M.E (x * y)) :=
  M.eq_center_add_base (x * y)

/-- Exact 5-term centered-product expansion of `paper.tex:1320`:
`(a - E a)(b - E b) = center(ab) - center((E a)b) - center(a(E b)) + E(ab) - (E a)(E b)`. -/
theorem center_mul_center_five_term (a b : A) :
    M.center a * M.center b =
      M.center (a * b) - M.center (M.ι (M.E a) * b) - M.center (a * M.ι (M.E b)) +
        M.ι (M.E (a * b)) - M.ι (M.E a * M.E b) := by
  simp only [center, M.E_mul_left, M.E_mul_right, mul_sub, sub_mul, map_mul]
  abel

end AmalgAlgebra

/-- Symbolic two-sided contractive algebra over a base, formalizing `paper.tex:1307-1314`:
base elements, side-tagged generators, degrees, and `ℓ¹`-contractive degree-nonincreasing
multiplication, base action, and conditional expectation expansions. -/
structure SymbolicAmalgSystem where
  Base : Type
  Gen : Side → Type
  degB : Base → ℕ
  degG : (s : Side) → Gen s → ℕ
  oneB : Base
  degB_one : degB oneB = 0
  mulB : Base → Base → List (ℝ × Base)
  mulSide : (s : Side) → Gen s → Gen s → List (ℝ × Gen s)
  actL : (s : Side) → Base → Gen s → List (ℝ × Gen s)
  actR : (s : Side) → Gen s → Base → List (ℝ × Gen s)
  expSide : (s : Side) → Gen s → List (ℝ × Base)
  mulB_l1 : ∀ b₁ b₂, l1Weight (mulB b₁ b₂) ≤ 1
  mulSide_l1 : ∀ s g₁ g₂, l1Weight (mulSide s g₁ g₂) ≤ 1
  actL_l1 : ∀ s b g, l1Weight (actL s b g) ≤ 1
  actR_l1 : ∀ s g b, l1Weight (actR s g b) ≤ 1
  expSide_l1 : ∀ s g, l1Weight (expSide s g) ≤ 1
  mulB_deg : ∀ b₁ b₂ t, t ∈ mulB b₁ b₂ → degB t.2 ≤ degB b₁ + degB b₂
  mulSide_deg : ∀ s g₁ g₂ t, t ∈ mulSide s g₁ g₂ → degG s t.2 ≤ degG s g₁ + degG s g₂
  actL_deg : ∀ s b g t, t ∈ actL s b g → degG s t.2 ≤ degB b + degG s g
  actR_deg : ∀ s g b t, t ∈ actR s g b → degG s t.2 ≤ degG s g + degB b
  expSide_deg : ∀ s g t, t ∈ expSide s g → degB t.2 ≤ degG s g

/-- Realization of a `SymbolicAmalgSystem` in an `ℝ`-algebra `A`. -/
structure Realization (S : SymbolicAmalgSystem) (A : Type*) [Ring A] [Algebra ℝ A] where
  evalB : S.Base → A
  evalG : (s : Side) → S.Gen s → A
  evalB_one : evalB S.oneB = 1
  eval_mulB : ∀ b₁ b₂, evalB b₁ * evalB b₂ = evalLin evalB (S.mulB b₁ b₂)
  eval_mulSide : ∀ s g₁ g₂, evalG s g₁ * evalG s g₂ = evalLin (evalG s) (S.mulSide s g₁ g₂)
  eval_actL : ∀ s b g, evalB b * evalG s g = evalLin (evalG s) (S.actL s b g)
  eval_actR : ∀ s g b, evalG s g * evalB b = evalLin (evalG s) (S.actR s g b)
  eval_exp_actL : ∀ s b g,
    evalLin (fun g' => evalLin evalB (S.expSide s g')) (S.actL s b g) =
      evalB b * evalLin evalB (S.expSide s g)
  eval_exp_actR : ∀ s g b,
    evalLin (fun g' => evalLin evalB (S.expSide s g')) (S.actR s g b) =
      evalLin evalB (S.expSide s g) * evalB b

/-- Symbolic conditional expectation evaluated in a realization `R`. -/
def evalExp {S : SymbolicAmalgSystem} {A : Type*} [Ring A] [Algebra ℝ A]
    (R : Realization S A) (s : Side) (g : S.Gen s) : A :=
  evalLin R.evalB (S.expSide s g)

/-- Model-centered generator `g - E_s(g)` evaluated in a realization `R`. -/
def evalCentered {S : SymbolicAmalgSystem} {A : Type*} [Ring A] [Algebra ℝ A]
    (R : Realization S A) (s : Side) (g : S.Gen s) : A :=
  R.evalG s g - evalExp R s g

/-- Product of raw generators for a symbolic word `w : List (Sigma S.Gen)`. -/
def evalRaw {S : SymbolicAmalgSystem} {A : Type*} [Ring A] [Algebra ℝ A]
    (R : Realization S A) : List (Sigma S.Gen) → A
  | [] => 1
  | ⟨s, g⟩ :: rest => R.evalG s g * evalRaw R rest

/-- Product of model-centered generators for a symbolic word `w : List (Sigma S.Gen)`. -/
def evalCenteredWord {S : SymbolicAmalgSystem} {A : Type*} [Ring A] [Algebra ℝ A]
    (R : Realization S A) : List (Sigma S.Gen) → A
  | [] => 1
  | ⟨s, g⟩ :: rest => evalCentered R s g * evalCenteredWord R rest

/-- Total degree of a symbolic word. -/
def totalDeg (S : SymbolicAmalgSystem) : List (Sigma S.Gen) → ℕ
  | [] => 0
  | ⟨s, g⟩ :: rest => S.degG s g + totalDeg S rest

@[simp] theorem totalDeg_nil (S : SymbolicAmalgSystem) : totalDeg S [] = 0 := rfl

@[simp] theorem totalDeg_cons (S : SymbolicAmalgSystem) (x : Sigma S.Gen)
    (w : List (Sigma S.Gen)) :
    totalDeg S (x :: w) = S.degG x.1 x.2 + totalDeg S w := rfl

theorem totalDeg_append (S : SymbolicAmalgSystem) (u v : List (Sigma S.Gen)) :
    totalDeg S (u ++ v) = totalDeg S u + totalDeg S v := by
  induction u with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append, totalDeg_cons, ih]
    omega

theorem evalCenteredWord_append {S : SymbolicAmalgSystem} {A : Type*} [Ring A] [Algebra ℝ A]
    (R : Realization S A) (u v : List (Sigma S.Gen)) :
    evalCenteredWord R (u ++ v) = evalCenteredWord R u * evalCenteredWord R v := by
  induction u with
  | nil => simp [evalCenteredWord]
  | cons x xs ih =>
    simp only [List.cons_append, evalCenteredWord, ih, mul_assoc]

theorem evalRaw_append {S : SymbolicAmalgSystem} {A : Type*} [Ring A] [Algebra ℝ A]
    (R : Realization S A) (u v : List (Sigma S.Gen)) :
    evalRaw R (u ++ v) = evalRaw R u * evalRaw R v := by
  induction u with
  | nil => simp [evalRaw]
  | cons x xs ih =>
    simp only [List.cons_append, evalRaw, ih, mul_assoc]

theorem evalB_mul_evalCentered {S : SymbolicAmalgSystem} {A : Type*} [Ring A] [Algebra ℝ A]
    (R : Realization S A) (s : Side) (b : S.Base) (g : S.Gen s) :
    R.evalB b * evalCentered R s g = evalLin (evalCentered R s) (S.actL s b g) := by
  rw [evalCentered, mul_sub, R.eval_actL, evalExp, ← R.eval_exp_actL, ← evalLin_sub]
  rfl

theorem evalCentered_mul_evalB {S : SymbolicAmalgSystem} {A : Type*} [Ring A] [Algebra ℝ A]
    (R : Realization S A) (s : Side) (g : S.Gen s) (b : S.Base) :
    evalCentered R s g * R.evalB b = evalLin (evalCentered R s) (S.actR s g b) := by
  rw [evalCentered, sub_mul, R.eval_actR, evalExp, ← R.eval_exp_actR, ← evalLin_sub]
  rfl

/-- Adjacent factors of a word come from opposite sides. -/
def IsAlternating {S : SymbolicAmalgSystem} : List (Sigma S.Gen) → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a.1 ≠ b.1 ∧ IsAlternating (b :: rest)

/-- A word of length `≥ 2` that alternates sides both linearly and cyclically (first and last
factors lie on opposite sides). -/
def IsCyclicallyAlternating {S : SymbolicAmalgSystem} (w : List (Sigma S.Gen)) : Prop :=
  IsAlternating w ∧ ∃ (a : Sigma S.Gen) (mid : List (Sigma S.Gen)) (b : Sigma S.Gen),
    w = a :: (mid ++ [b]) ∧ a.1 ≠ b.1

theorem IsCyclicallyAlternating.two_le_length {S : SymbolicAmalgSystem} {w : List (Sigma S.Gen)}
    (hw : IsCyclicallyAlternating w) : 2 ≤ w.length := by
  rcases hw.2 with ⟨a, mid, b, rfl, _⟩
  simp only [List.length_cons, List.length_append]
  omega

/-- Symbolic 5-term merge of two same-side centered generators `g₁, g₂` (`paper.tex:1320`):
returns `(centeredPart, basePart)` with `ℓ¹` costs `≤ 3` and `≤ 2` (total `≤ 5`). -/
def mergeCenteredGen (S : SymbolicAmalgSystem) (s : Side) (g₁ g₂ : S.Gen s) :
    List (ℝ × S.Gen s) × List (ℝ × S.Base) :=
  let c1 := S.mulSide s g₁ g₂
  let c2 := scaleCombo (-1) (bindCombo (S.expSide s g₁) fun b => S.actL s b g₂)
  let c3 := scaleCombo (-1) (bindCombo (S.expSide s g₂) fun b => S.actR s g₁ b)
  let b1 := bindCombo (S.mulSide s g₁ g₂) (S.expSide s)
  let b2 := scaleCombo (-1) (bindCombo (S.expSide s g₁) fun b₁ =>
    bindCombo (S.expSide s g₂) fun b₂ => S.mulB b₁ b₂)
  (c1 ++ c2 ++ c3, b1 ++ b2)

theorem mergeCenteredGen_l1_fst (S : SymbolicAmalgSystem) (s : Side) (g₁ g₂ : S.Gen s) :
    l1Weight (mergeCenteredGen S s g₁ g₂).1 ≤ 3 := by
  unfold mergeCenteredGen
  dsimp only
  rw [l1Weight_append, l1Weight_append, l1Weight_scaleCombo, l1Weight_scaleCombo,
    abs_neg, abs_one, one_mul, one_mul]
  have h1 : l1Weight (S.mulSide s g₁ g₂) ≤ 1 := S.mulSide_l1 s g₁ g₂
  have h2 : l1Weight (bindCombo (S.expSide s g₁) fun b => S.actL s b g₂) ≤ 1 := by
    refine (l1Weight_bindCombo_le _ _ 1 fun t _ => S.actL_l1 s t.2 g₂).trans ?_
    rw [mul_one]
    exact S.expSide_l1 s g₁
  have h3 : l1Weight (bindCombo (S.expSide s g₂) fun b => S.actR s g₁ b) ≤ 1 := by
    refine (l1Weight_bindCombo_le _ _ 1 fun t _ => S.actR_l1 s g₁ t.2).trans ?_
    rw [mul_one]
    exact S.expSide_l1 s g₂
  linarith

theorem mergeCenteredGen_l1_snd (S : SymbolicAmalgSystem) (s : Side) (g₁ g₂ : S.Gen s) :
    l1Weight (mergeCenteredGen S s g₁ g₂).2 ≤ 2 := by
  unfold mergeCenteredGen
  dsimp only
  rw [l1Weight_append, l1Weight_scaleCombo, abs_neg, abs_one, one_mul]
  have h1 : l1Weight (bindCombo (S.mulSide s g₁ g₂) (S.expSide s)) ≤ 1 := by
    refine (l1Weight_bindCombo_le _ _ 1 fun t _ => S.expSide_l1 s t.2).trans ?_
    rw [mul_one]
    exact S.mulSide_l1 s g₁ g₂
  have h2 : l1Weight (bindCombo (S.expSide s g₁) fun b₁ =>
      bindCombo (S.expSide s g₂) fun b₂ => S.mulB b₁ b₂) ≤ 1 := by
    refine (l1Weight_bindCombo_le _ _ 1 fun t _ => ?_).trans ?_
    · refine (l1Weight_bindCombo_le _ _ 1 fun u _ => S.mulB_l1 t.2 u.2).trans ?_
      rw [mul_one]
      exact S.expSide_l1 s g₂
    · rw [mul_one]
      exact S.expSide_l1 s g₁
  linarith

theorem mergeCenteredGen_deg_fst (S : SymbolicAmalgSystem) (s : Side) (g₁ g₂ : S.Gen s) :
    ∀ t ∈ (mergeCenteredGen S s g₁ g₂).1, S.degG s t.2 ≤ S.degG s g₁ + S.degG s g₂ := by
  intro t ht
  unfold mergeCenteredGen at ht
  dsimp only at ht
  rw [List.mem_append, List.mem_append] at ht
  rcases ht with (h1 | h2) | h3
  · exact S.mulSide_deg s g₁ g₂ t h1
  · rw [mem_scaleCombo] at h2
    rcases h2 with ⟨u, hu, rfl⟩
    rw [mem_bindCombo] at hu
    rcases hu with ⟨b, hb, v, hv, rfl⟩
    have hdb := S.expSide_deg s g₁ b hb
    have hdv := S.actL_deg s b.2 g₂ v hv
    dsimp only at hdb hdv ⊢
    omega
  · rw [mem_scaleCombo] at h3
    rcases h3 with ⟨u, hu, rfl⟩
    rw [mem_bindCombo] at hu
    rcases hu with ⟨b, hb, v, hv, rfl⟩
    have hdb := S.expSide_deg s g₂ b hb
    have hdv := S.actR_deg s g₁ b.2 v hv
    dsimp only at hdb hdv ⊢
    omega

theorem mergeCenteredGen_deg_snd (S : SymbolicAmalgSystem) (s : Side) (g₁ g₂ : S.Gen s) :
    ∀ t ∈ (mergeCenteredGen S s g₁ g₂).2, S.degB t.2 ≤ S.degG s g₁ + S.degG s g₂ := by
  intro t ht
  unfold mergeCenteredGen at ht
  dsimp only at ht
  rw [List.mem_append] at ht
  rcases ht with h1 | h2
  · rw [mem_bindCombo] at h1
    rcases h1 with ⟨g, hg, v, hv, rfl⟩
    have hdg := S.mulSide_deg s g₁ g₂ g hg
    have hdv := S.expSide_deg s g.2 v hv
    dsimp only at hdg hdv ⊢
    omega
  · rw [mem_scaleCombo] at h2
    rcases h2 with ⟨u, hu, rfl⟩
    rw [mem_bindCombo] at hu
    rcases hu with ⟨b₁, hb₁, v, hv, rfl⟩
    rw [mem_bindCombo] at hv
    rcases hv with ⟨b₂, hb₂, w, hw, rfl⟩
    have hd1 := S.expSide_deg s g₁ b₁ hb₁
    have hd2 := S.expSide_deg s g₂ b₂ hb₂
    have hdw := S.mulB_deg b₁.2 b₂.2 w hw
    dsimp only at hd1 hd2 hdw ⊢
    omega

/-- Exact evaluation of the symbolic 5-term centered merge in any realization `R`. -/
theorem mergeCenteredGen_eval {S : SymbolicAmalgSystem} {A : Type*} [Ring A] [Algebra ℝ A]
    (R : Realization S A) (s : Side) (g₁ g₂ : S.Gen s) :
    evalCentered R s g₁ * evalCentered R s g₂ =
      evalLin (evalCentered R s) (mergeCenteredGen S s g₁ g₂).1 +
        evalLin R.evalB (mergeCenteredGen S s g₁ g₂).2 := by
  unfold mergeCenteredGen
  dsimp only
  rw [evalLin_append, evalLin_append, evalLin_append,
    evalLin_scaleCombo, evalLin_scaleCombo, evalLin_scaleCombo,
    neg_one_smul, neg_one_smul, neg_one_smul]
  have hc1 : evalLin (evalCentered R s) (S.mulSide s g₁ g₂) =
      R.evalG s g₁ * R.evalG s g₂ - evalLin (evalExp R s) (S.mulSide s g₁ g₂) := by
    rw [R.eval_mulSide s g₁ g₂, ← evalLin_sub]
    rfl
  have hc2 : evalLin (evalCentered R s)
        (bindCombo (S.expSide s g₁) fun b => S.actL s b g₂) =
      evalExp R s g₁ * evalCentered R s g₂ := by
    rw [evalLin_bindCombo, evalExp, evalLin_mul_right]
    exact evalLin_congr fun t _ => (evalB_mul_evalCentered R s t.2 g₂).symm
  have hc3 : evalLin (evalCentered R s)
        (bindCombo (S.expSide s g₂) fun b => S.actR s g₁ b) =
      evalCentered R s g₁ * evalExp R s g₂ := by
    rw [evalLin_bindCombo, evalExp, evalLin_mul_left]
    exact evalLin_congr fun t _ => (evalCentered_mul_evalB R s g₁ t.2).symm
  have hb1 : evalLin R.evalB (bindCombo (S.mulSide s g₁ g₂) (S.expSide s)) =
      evalLin (evalExp R s) (S.mulSide s g₁ g₂) := by
    rw [evalLin_bindCombo]
    rfl
  have hb2 : evalLin R.evalB (bindCombo (S.expSide s g₁) fun b₁ =>
        bindCombo (S.expSide s g₂) fun b₂ => S.mulB b₁ b₂) =
      evalExp R s g₁ * evalExp R s g₂ := by
    rw [evalLin_bindCombo, evalExp, evalLin_mul_right]
    refine evalLin_congr fun t _ => ?_
    rw [evalLin_bindCombo, evalExp, evalLin_mul_left]
    exact evalLin_congr fun u _ => (R.eval_mulB t.2 u.2).symm
  rw [hc1, hc2, hc3, hb1, hb2]
  simp only [evalCentered, mul_sub, sub_mul]
  abel

/-- Output of the cyclic centering-and-contraction engine: pure base terms (length `0`),
single centered generators (length `1`), and cyclically alternating centered words
(length `≥ 2`). -/
structure ReducedCombo (S : SymbolicAmalgSystem) where
  baseTerms : List (ℝ × S.Base)
  singleCentered : List (ℝ × Sigma S.Gen)
  altWords : List (ℝ × List (Sigma S.Gen))

namespace ReducedCombo

variable {S : SymbolicAmalgSystem}

def empty : ReducedCombo S := ⟨[], [], []⟩

def append (r₁ r₂ : ReducedCombo S) : ReducedCombo S :=
  ⟨r₁.baseTerms ++ r₂.baseTerms, r₁.singleCentered ++ r₂.singleCentered,
    r₁.altWords ++ r₂.altWords⟩

def scale (c : ℝ) (r : ReducedCombo S) : ReducedCombo S :=
  ⟨scaleCombo c r.baseTerms, scaleCombo c r.singleCentered, scaleCombo c r.altWords⟩

def l1Weight (r : ReducedCombo S) : ℝ :=
  AmalgamatedCentering.l1Weight r.baseTerms +
    AmalgamatedCentering.l1Weight r.singleCentered +
    AmalgamatedCentering.l1Weight r.altWords

theorem l1Weight_empty : (empty (S := S)).l1Weight = 0 := by
  simp [l1Weight, empty]

theorem l1Weight_append (r₁ r₂ : ReducedCombo S) :
    (r₁.append r₂).l1Weight = r₁.l1Weight + r₂.l1Weight := by
  simp only [l1Weight, append, AmalgamatedCentering.l1Weight_append]
  ring

theorem l1Weight_scale (c : ℝ) (r : ReducedCombo S) :
    (r.scale c).l1Weight = |c| * r.l1Weight := by
  simp only [l1Weight, scale, AmalgamatedCentering.l1Weight_scaleCombo]
  ring

theorem l1Weight_nonneg (r : ReducedCombo S) : 0 ≤ r.l1Weight :=
  add_nonneg (add_nonneg (AmalgamatedCentering.l1Weight_nonneg _)
    (AmalgamatedCentering.l1Weight_nonneg _)) (AmalgamatedCentering.l1Weight_nonneg _)

/-- Combine a weighted list of reduced outputs. -/
def bind {α : Type*} (L : List (ℝ × α)) (f : α → ReducedCombo S) : ReducedCombo S :=
  match L with
  | [] => empty
  | (c, a) :: rest => ((f a).scale c).append (bind rest f)

theorem l1Weight_bind_le {α : Type*} (L : List (ℝ × α)) (f : α → ReducedCombo S) {B : ℝ}
    (hf : ∀ t ∈ L, (f t.2).l1Weight ≤ B) :
    (bind L f).l1Weight ≤ AmalgamatedCentering.l1Weight L * B := by
  induction L with
  | nil => simp [bind, l1Weight_empty]
  | cons t ts ih =>
    rcases t with ⟨c, a⟩
    rw [bind, l1Weight_append, l1Weight_scale, AmalgamatedCentering.l1Weight_cons, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hf (c, a) (by simp)) (abs_nonneg _))
      (ih fun x hx => hf x (by simp [hx]))

end ReducedCombo

/-- Evaluate the trace of a `ReducedCombo` in a realization `R` under `τ : A →ₗ[ℝ] ℝ`. -/
def evalTraceCombo {S : SymbolicAmalgSystem} {A : Type*} [Ring A] [Algebra ℝ A]
    (R : Realization S A) (τ : A →ₗ[ℝ] ℝ) (rc : ReducedCombo S) : ℝ :=
  (rc.baseTerms.map fun t => t.1 * τ (R.evalB t.2)).sum +
    (rc.singleCentered.map fun t => t.1 * τ (evalCentered R t.2.1 t.2.2)).sum +
    (rc.altWords.map fun t => t.1 * τ (evalCenteredWord R t.2)).sum

theorem evalTraceCombo_empty {S : SymbolicAmalgSystem} {A : Type*} [Ring A] [Algebra ℝ A]
    (R : Realization S A) (τ : A →ₗ[ℝ] ℝ) :
    evalTraceCombo R τ ReducedCombo.empty = 0 := by
  simp [evalTraceCombo, ReducedCombo.empty]

theorem evalTraceCombo_append {S : SymbolicAmalgSystem} {A : Type*} [Ring A] [Algebra ℝ A]
    (R : Realization S A) (τ : A →ₗ[ℝ] ℝ) (r₁ r₂ : ReducedCombo S) :
    evalTraceCombo R τ (r₁.append r₂) =
      evalTraceCombo R τ r₁ + evalTraceCombo R τ r₂ := by
  simp only [evalTraceCombo, ReducedCombo.append, List.map_append, List.sum_append]
  ring

private lemma sum_map_scaleCombo {α : Type*} (c : ℝ) (L : List (ℝ × α)) (g : α → ℝ) :
    ((scaleCombo c L).map fun t => t.1 * g t.2).sum = c * (L.map fun t => t.1 * g t.2).sum := by
  induction L with
  | nil => simp [scaleCombo]
  | cons t ts ih =>
    simp only [scaleCombo, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    ring

theorem evalTraceCombo_scale {S : SymbolicAmalgSystem} {A : Type*} [Ring A] [Algebra ℝ A]
    (R : Realization S A) (τ : A →ₗ[ℝ] ℝ) (c : ℝ) (r : ReducedCombo S) :
    evalTraceCombo R τ (r.scale c) = c * evalTraceCombo R τ r := by
  unfold evalTraceCombo ReducedCombo.scale
  dsimp only
  rw [sum_map_scaleCombo c r.baseTerms (fun b => τ (R.evalB b)),
    sum_map_scaleCombo c r.singleCentered (fun x => τ (evalCentered R x.1 x.2)),
    sum_map_scaleCombo c r.altWords (fun u => τ (evalCenteredWord R u))]
  ring

theorem evalTraceCombo_bind {S : SymbolicAmalgSystem} {A : Type*} [Ring A] [Algebra ℝ A]
    (R : Realization S A) (τ : A →ₗ[ℝ] ℝ) {α : Type*}
    (L : List (ℝ × α)) (f : α → ReducedCombo S) :
    evalTraceCombo R τ (ReducedCombo.bind L f) =
      (L.map fun t => t.1 * evalTraceCombo R τ (f t.2)).sum := by
  induction L with
  | nil => simp [ReducedCombo.bind, evalTraceCombo_empty]
  | cons t ts ih =>
    rcases t with ⟨c, a⟩
    rw [ReducedCombo.bind, evalTraceCombo_append, evalTraceCombo_scale, ih,
      List.map_cons, List.sum_cons]

/-- Structural validity invariant for reduced outputs: degree bounds and cyclic alternation. -/
structure ValidReduced (S : SymbolicAmalgSystem) (maxLen maxDeg : ℕ)
    (rc : ReducedCombo S) : Prop where
  base_deg : ∀ t ∈ rc.baseTerms, S.degB t.2 ≤ maxDeg
  single_deg : ∀ t ∈ rc.singleCentered, S.degG t.2.1 t.2.2 ≤ maxDeg
  alt_cyc : ∀ t ∈ rc.altWords, IsCyclicallyAlternating t.2
  alt_len : ∀ t ∈ rc.altWords, t.2.length ≤ maxLen
  alt_deg : ∀ t ∈ rc.altWords, totalDeg S t.2 ≤ maxDeg

theorem ValidReduced.mono {S : SymbolicAmalgSystem} {l₁ l₂ d₁ d₂ : ℕ} {rc : ReducedCombo S}
    (h : ValidReduced S l₁ d₁ rc) (hl : l₁ ≤ l₂) (hd : d₁ ≤ d₂) :
    ValidReduced S l₂ d₂ rc where
  base_deg t ht := (h.base_deg t ht).trans hd
  single_deg t ht := (h.single_deg t ht).trans hd
  alt_cyc t ht := h.alt_cyc t ht
  alt_len t ht := (h.alt_len t ht).trans hl
  alt_deg t ht := (h.alt_deg t ht).trans hd

theorem ValidReduced.empty (S : SymbolicAmalgSystem) (l d : ℕ) :
    ValidReduced S l d ReducedCombo.empty where
  base_deg _ h := by cases h
  single_deg _ h := by cases h
  alt_cyc _ h := by cases h
  alt_len _ h := by cases h
  alt_deg _ h := by cases h

theorem ValidReduced.append {S : SymbolicAmalgSystem} {l d : ℕ} {r₁ r₂ : ReducedCombo S}
    (h₁ : ValidReduced S l d r₁) (h₂ : ValidReduced S l d r₂) :
    ValidReduced S l d (r₁.append r₂) where
  base_deg t ht := by
    rcases List.mem_append.mp ht with h | h
    · exact h₁.base_deg t h
    · exact h₂.base_deg t h
  single_deg t ht := by
    rcases List.mem_append.mp ht with h | h
    · exact h₁.single_deg t h
    · exact h₂.single_deg t h
  alt_cyc t ht := by
    rcases List.mem_append.mp ht with h | h
    · exact h₁.alt_cyc t h
    · exact h₂.alt_cyc t h
  alt_len t ht := by
    rcases List.mem_append.mp ht with h | h
    · exact h₁.alt_len t h
    · exact h₂.alt_len t h
  alt_deg t ht := by
    rcases List.mem_append.mp ht with h | h
    · exact h₁.alt_deg t h
    · exact h₂.alt_deg t h

theorem ValidReduced.scale {S : SymbolicAmalgSystem} {l d : ℕ} {r : ReducedCombo S}
    (h : ValidReduced S l d r) (c : ℝ) : ValidReduced S l d (r.scale c) where
  base_deg t ht := by
    rcases mem_scaleCombo.mp ht with ⟨u, hu, rfl⟩
    exact h.base_deg u hu
  single_deg t ht := by
    rcases mem_scaleCombo.mp ht with ⟨u, hu, rfl⟩
    exact h.single_deg u hu
  alt_cyc t ht := by
    rcases mem_scaleCombo.mp ht with ⟨u, hu, rfl⟩
    exact h.alt_cyc u hu
  alt_len t ht := by
    rcases mem_scaleCombo.mp ht with ⟨u, hu, rfl⟩
    exact h.alt_len u hu
  alt_deg t ht := by
    rcases mem_scaleCombo.mp ht with ⟨u, hu, rfl⟩
    exact h.alt_deg u hu

theorem ValidReduced.bind {S : SymbolicAmalgSystem} {α : Type*} {l d : ℕ}
    (L : List (ℝ × α)) (f : α → ReducedCombo S)
    (hf : ∀ t ∈ L, ValidReduced S l d (f t.2)) :
    ValidReduced S l d (ReducedCombo.bind L f) := by
  induction L with
  | nil => exact ValidReduced.empty S l d
  | cons t ts ih =>
    rcases t with ⟨c, a⟩
    exact ((hf (c, a) (by simp)).scale c).append (ih fun x hx => hf x (by simp [hx]))

/-- Witness for two adjacent same-side factors inside a centered word. -/
structure SameSideSplit (S : SymbolicAmalgSystem) where
  pre : List (Sigma S.Gen)
  side : Side
  g₁ : S.Gen side
  g₂ : S.Gen side
  post : List (Sigma S.Gen)

/-- Locate the leftmost pair of adjacent factors on the same side. -/
def findSameSide (S : SymbolicAmalgSystem) :
    List (Sigma S.Gen) → Option (SameSideSplit S)
  | [] => none
  | [_] => none
  | ⟨s₁, g₁⟩ :: ⟨s₂, g₂⟩ :: rest =>
    if h : s₁ = s₂ then
      some ⟨[], s₁, g₁, h.symm ▸ g₂, rest⟩
    else
      (findSameSide S (⟨s₂, g₂⟩ :: rest)).map fun sp =>
        ⟨⟨s₁, g₁⟩ :: sp.pre, sp.side, sp.g₁, sp.g₂, sp.post⟩

theorem findSameSide_some (S : SymbolicAmalgSystem) :
    ∀ (w : List (Sigma S.Gen)) (sp : SameSideSplit S),
      findSameSide S w = some sp →
      w = sp.pre ++ [⟨sp.side, sp.g₁⟩, ⟨sp.side, sp.g₂⟩] ++ sp.post
  | [], _, h => by cases h
  | [_], _, h => by cases h
  | ⟨s₁, g₁⟩ :: ⟨s₂, g₂⟩ :: rest, sp, h => by
    simp only [findSameSide] at h
    split_ifs at h with hs
    · subst hs
      cases h
      rfl
    · cases hrec : findSameSide S (⟨s₂, g₂⟩ :: rest) with
      | none => simp [hrec] at h
      | some sp' =>
        simp only [hrec, Option.map_some, Option.some.injEq] at h
        subst h
        simpa using congrArg (List.cons ⟨s₁, g₁⟩)
          (findSameSide_some S (⟨s₂, g₂⟩ :: rest) sp' hrec)

theorem findSameSide_none (S : SymbolicAmalgSystem) :
    ∀ w : List (Sigma S.Gen), findSameSide S w = none → IsAlternating w
  | [], _ => trivial
  | [_], _ => trivial
  | ⟨s₁, g₁⟩ :: ⟨s₂, g₂⟩ :: rest, h => by
    simp only [findSameSide] at h
    by_cases hs : s₁ = s₂
    · simp [hs] at h
    · simp only [hs, ↓reduceDIte] at h
      cases hrec : findSameSide S (⟨s₂, g₂⟩ :: rest) with
      | none => exact ⟨hs, findSameSide_none S (⟨s₂, g₂⟩ :: rest) hrec⟩
      | some _ => simp [hrec] at h

/-- Split a nonempty list into `(init, last)` with `l = init ++ [last]`. -/
def splitInitLast {α : Type*} : List α → Option (List α × α)
  | [] => none
  | [x] => some ([], x)
  | x :: y :: rest =>
    (splitInitLast (y :: rest)).map fun p => (x :: p.1, p.2)

theorem splitInitLast_some {α : Type*} :
    ∀ (l : List α) (init : List α) (last : α),
      splitInitLast l = some (init, last) → l = init ++ [last]
  | [], _, _, h => by cases h
  | [x], _, _, h => by cases h; rfl
  | x :: y :: rest, init, last, h => by
    simp only [splitInitLast] at h
    cases hrec : splitInitLast (y :: rest) with
    | none => simp [hrec] at h
    | some p =>
      simp only [hrec, Option.map_some, Option.some.injEq] at h
      cases h
      simpa using congrArg (List.cons x) (splitInitLast_some (y :: rest) p.1 p.2 hrec)

theorem splitInitLast_none_iff {α : Type*} :
    ∀ l : List α, splitInitLast l = none ↔ l = []
  | [] => by simp [splitInitLast]
  | [x] => by simp [splitInitLast]
  | x :: y :: rest => by
    have hne : splitInitLast (y :: rest) ≠ none := by
      intro h
      have := (splitInitLast_none_iff (y :: rest)).mp h
      cases this
    cases hrec : splitInitLast (y :: rest) with
    | none => exact (hne hrec).elim
    | some p => simp [splitInitLast, hrec]

/-- Absorb a base element `b` between `pre` and `post` using bimodularity, or return a pure
base term when both `pre` and `post` are empty. -/
def absorbBaseIntoNeighbors (S : SymbolicAmalgSystem)
    (recCall : List (Sigma S.Gen) → ReducedCombo S)
    (pre : List (Sigma S.Gen)) (b : S.Base) (post : List (Sigma S.Gen)) : ReducedCombo S :=
  match post with
  | ⟨s', h⟩ :: post' =>
    ReducedCombo.bind (S.actL s' b h) fun h' => recCall (pre ++ ⟨s', h'⟩ :: post')
  | [] =>
    match splitInitLast pre with
    | none => ⟨[(1, b)], [], []⟩
    | some (pre', ⟨s', h⟩) =>
      ReducedCombo.bind (S.actR s' h b) fun h' => recCall (pre' ++ [⟨s', h'⟩])

/-- Apply the 5-term centered merge to `pre ++ [⟨s, g₁⟩, ⟨s, g₂⟩] ++ post` and recursively
contract every shorter word via `recCall`. -/
def mergeAndRecurse (S : SymbolicAmalgSystem) (recCall : List (Sigma S.Gen) → ReducedCombo S)
    (pre : List (Sigma S.Gen)) (s : Side) (g₁ g₂ : S.Gen s) (post : List (Sigma S.Gen)) :
    ReducedCombo S :=
  let merged := mergeCenteredGen S s g₁ g₂
  let centeredPart :=
    ReducedCombo.bind merged.1 fun g' => recCall (pre ++ ⟨s, g'⟩ :: post)
  let basePart :=
    ReducedCombo.bind merged.2 fun b => absorbBaseIntoNeighbors S recCall pre b post
  centeredPart.append basePart

/-- Fuel-indexed cyclic centering-and-contraction algorithm (`paper.tex:1319-1322`). -/
def contractCenteredFuel (S : SymbolicAmalgSystem) :
    ℕ → List (Sigma S.Gen) → ReducedCombo S
  | 0, _ => ⟨[(1, S.oneB)], [], []⟩
  | fuel + 1, w =>
    match w with
    | [] => ⟨[(1, S.oneB)], [], []⟩
    | [x] => ⟨[], [(1, x)], []⟩
    | x :: y :: rest =>
      match findSameSide S (x :: y :: rest) with
      | some sp =>
        mergeAndRecurse S (contractCenteredFuel S fuel) sp.pre sp.side sp.g₁ sp.g₂ sp.post
      | none =>
        match splitInitLast (y :: rest) with
        | none => ⟨[], [(1, x)], []⟩
        | some (mid, last) =>
          if h : x.1 = last.1 then
            mergeAndRecurse S (contractCenteredFuel S fuel) [] x.1 (h.symm ▸ last.2) x.2 mid
          else
            ⟨[], [], [(1, x :: y :: rest)]⟩

/-- Contract any centered word `w` into base terms, single centered generators, and
cyclically alternating centered words at exponential cost `≤ 5 ^ w.length`. -/
def contractCentered (S : SymbolicAmalgSystem) (w : List (Sigma S.Gen)) : ReducedCombo S :=
  contractCenteredFuel S w.length w

private lemma sum_map_linear {α A : Type*} [AddCommMonoid A] [Module ℝ A]
    (τ : A →ₗ[ℝ] ℝ) (f : α → A) (L : List (ℝ × α)) :
    (L.map fun t => t.1 * τ (f t.2)).sum = τ (evalLin f L) := by
  rw [map_evalLin, evalLin_real_eq_sum]

private lemma absorbBase_evalTrace {S : SymbolicAmalgSystem} {A : Type*} [Ring A] [Algebra ℝ A]
    (R : Realization S A) (τ : A →ₗ[ℝ] ℝ)
    (recCall : List (Sigma S.Gen) → ReducedCombo S)
    (pre : List (Sigma S.Gen)) (b : S.Base) (post : List (Sigma S.Gen))
    (hrec : ∀ u : List (Sigma S.Gen), u.length = pre.length + post.length →
      evalTraceCombo R τ (recCall u) = τ (evalCenteredWord R u)) :
    evalTraceCombo R τ (absorbBaseIntoNeighbors S recCall pre b post) =
      τ (evalCenteredWord R pre * R.evalB b * evalCenteredWord R post) := by
  cases post with
  | cons p post' =>
    rcases p with ⟨s', h⟩
    simp only [absorbBaseIntoNeighbors, evalTraceCombo_bind]
    have hcongr : ∀ t ∈ S.actL s' b h,
        evalTraceCombo R τ (recCall (pre ++ ⟨s', t.2⟩ :: post')) =
          τ (evalCenteredWord R pre * evalCentered R s' t.2 * evalCenteredWord R post') := by
      intro t _
      rw [hrec _ (by simp), evalCenteredWord_append, evalCenteredWord, mul_assoc]
    have hmap : ((S.actL s' b h).map fun t =>
          t.1 * evalTraceCombo R τ (recCall (pre ++ ⟨s', t.2⟩ :: post'))).sum =
        ((S.actL s' b h).map fun t =>
          t.1 * τ (evalCenteredWord R pre * evalCentered R s' t.2 *
            evalCenteredWord R post')).sum := by
      congr 1
      exact List.map_congr_left fun t ht => congrArg (t.1 * ·) (hcongr t ht)
    rw [hmap, sum_map_linear τ (fun h' =>
          evalCenteredWord R pre * evalCentered R s' h' * evalCenteredWord R post'),
      ← evalLin_mul_right, ← evalLin_mul_left, ← evalB_mul_evalCentered, evalCenteredWord]
    simp only [mul_assoc]
  | nil =>
    simp only [absorbBaseIntoNeighbors]
    cases hsp : splitInitLast pre with
    | none =>
      have hpre : pre = [] := (splitInitLast_none_iff pre).mp hsp
      subst hpre
      simp [evalTraceCombo, evalCenteredWord]
    | some p =>
      rcases p with ⟨pre', last⟩
      rcases last with ⟨s', h⟩
      have hpre : pre = pre' ++ [⟨s', h⟩] := splitInitLast_some pre pre' ⟨s', h⟩ hsp
      have hlen : pre'.length + 1 = pre.length := by
        rw [hpre, List.length_append, List.length_singleton]
      simp only [evalTraceCombo_bind]
      have hcongr : ∀ t ∈ S.actR s' h b,
          evalTraceCombo R τ (recCall (pre' ++ [⟨s', t.2⟩])) =
            τ (evalCenteredWord R pre' * evalCentered R s' t.2) := by
        intro t _
        rw [hrec _ (by simp [hlen]), evalCenteredWord_append,
          evalCenteredWord, evalCenteredWord, mul_one]
      have hmap : ((S.actR s' h b).map fun t =>
            t.1 * evalTraceCombo R τ (recCall (pre' ++ [⟨s', t.2⟩]))).sum =
          ((S.actR s' h b).map fun t =>
            t.1 * τ (evalCenteredWord R pre' * evalCentered R s' t.2)).sum := by
        congr 1
        exact List.map_congr_left fun t ht => congrArg (t.1 * ·) (hcongr t ht)
      rw [hmap, sum_map_linear τ (fun h' => evalCenteredWord R pre' * evalCentered R s' h'),
        ← evalLin_mul_left, ← evalCentered_mul_evalB, hpre, evalCenteredWord_append]
      simp only [evalCenteredWord, mul_one, mul_assoc]

private lemma mergeAndRecurse_evalTrace {S : SymbolicAmalgSystem} {A : Type*}
    [Ring A] [Algebra ℝ A] (R : Realization S A) (τ : A →ₗ[ℝ] ℝ)
    (recCall : List (Sigma S.Gen) → ReducedCombo S)
    (pre : List (Sigma S.Gen)) (s : Side) (g₁ g₂ : S.Gen s) (post : List (Sigma S.Gen))
    (hrec : ∀ u : List (Sigma S.Gen), u.length ≤ pre.length + post.length + 1 →
      evalTraceCombo R τ (recCall u) = τ (evalCenteredWord R u)) :
    evalTraceCombo R τ (mergeAndRecurse S recCall pre s g₁ g₂ post) =
      τ (evalCenteredWord R (pre ++ [⟨s, g₁⟩, ⟨s, g₂⟩] ++ post)) := by
  unfold mergeAndRecurse
  rw [evalTraceCombo_append, evalTraceCombo_bind, evalTraceCombo_bind]
  set merged := mergeCenteredGen S s g₁ g₂
  have hc_map : (merged.1.map fun t =>
        t.1 * evalTraceCombo R τ (recCall (pre ++ ⟨s, t.2⟩ :: post))).sum =
      τ (evalCenteredWord R pre * evalLin (evalCentered R s) merged.1 *
        evalCenteredWord R post) := by
    have hcongr : (merged.1.map fun t =>
          t.1 * evalTraceCombo R τ (recCall (pre ++ ⟨s, t.2⟩ :: post))).sum =
        (merged.1.map fun t =>
          t.1 * τ (evalCenteredWord R pre * evalCentered R s t.2 *
            evalCenteredWord R post)).sum := by
      congr 1
      refine List.map_congr_left fun t _ => congrArg (t.1 * ·) ?_
      rw [hrec _ (by simp; omega), evalCenteredWord_append, evalCenteredWord, mul_assoc]
    rw [hcongr, sum_map_linear τ (fun g' =>
          evalCenteredWord R pre * evalCentered R s g' * evalCenteredWord R post),
      ← evalLin_mul_right, ← evalLin_mul_left]
  have hb_map : (merged.2.map fun t =>
        t.1 * evalTraceCombo R τ (absorbBaseIntoNeighbors S recCall pre t.2 post)).sum =
      τ (evalCenteredWord R pre * evalLin R.evalB merged.2 * evalCenteredWord R post) := by
    have hcongr : (merged.2.map fun t =>
          t.1 * evalTraceCombo R τ (absorbBaseIntoNeighbors S recCall pre t.2 post)).sum =
        (merged.2.map fun t =>
          t.1 * τ (evalCenteredWord R pre * R.evalB t.2 * evalCenteredWord R post)).sum := by
      congr 1
      refine List.map_congr_left fun t _ => congrArg (t.1 * ·) ?_
      exact absorbBase_evalTrace R τ recCall pre t.2 post fun u hu => hrec u (by omega)
    rw [hcongr, sum_map_linear τ (fun b =>
          evalCenteredWord R pre * R.evalB b * evalCenteredWord R post),
      ← evalLin_mul_right, ← evalLin_mul_left]
  rw [hc_map, hb_map, ← map_add, ← add_mul, ← mul_add, ← mergeCenteredGen_eval R s g₁ g₂]
  simp only [evalCenteredWord_append, evalCenteredWord, mul_one, mul_assoc]

private lemma absorbBase_l1_le {S : SymbolicAmalgSystem}
    (recCall : List (Sigma S.Gen) → ReducedCombo S)
    (pre : List (Sigma S.Gen)) (b : S.Base) (post : List (Sigma S.Gen)) {B : ℝ} (hB : 1 ≤ B)
    (hrec : ∀ u : List (Sigma S.Gen), u.length = pre.length + post.length →
      (recCall u).l1Weight ≤ B) :
    (absorbBaseIntoNeighbors S recCall pre b post).l1Weight ≤ B := by
  cases post with
  | cons p post' =>
    rcases p with ⟨s', h⟩
    simp only [absorbBaseIntoNeighbors]
    refine (ReducedCombo.l1Weight_bind_le (S.actL s' b h)
      (fun h' => recCall (pre ++ ⟨s', h'⟩ :: post')) fun t _ =>
      hrec _ (by simp)).trans ?_
    have hB0 : 0 ≤ B := by linarith
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (S.actL_l1 s' b h) hB0
  | nil =>
    simp only [absorbBaseIntoNeighbors]
    cases hsp : splitInitLast pre with
    | none =>
      simpa [ReducedCombo.l1Weight, l1Weight] using hB
    | some p =>
      rcases p with ⟨pre', last⟩
      rcases last with ⟨s', h⟩
      have hpre : pre = pre' ++ [⟨s', h⟩] := splitInitLast_some pre pre' ⟨s', h⟩ hsp
      have hlen : pre'.length + 1 = pre.length := by
        rw [hpre, List.length_append, List.length_singleton]
      refine (ReducedCombo.l1Weight_bind_le (S.actR s' h b)
        (fun h' => recCall (pre' ++ [⟨s', h'⟩])) fun t _ =>
        hrec _ (by simp [hlen])).trans ?_
      have hB0 : 0 ≤ B := by linarith
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (S.actR_l1 s' h b) hB0

private lemma mergeAndRecurse_l1_le {S : SymbolicAmalgSystem}
    (recCall : List (Sigma S.Gen) → ReducedCombo S)
    (pre : List (Sigma S.Gen)) (s : Side) (g₁ g₂ : S.Gen s) (post : List (Sigma S.Gen))
    {B : ℝ} (hB : 1 ≤ B)
    (hrec : ∀ u : List (Sigma S.Gen), u.length ≤ pre.length + post.length + 1 →
      (recCall u).l1Weight ≤ B) :
    (mergeAndRecurse S recCall pre s g₁ g₂ post).l1Weight ≤ 5 * B := by
  unfold mergeAndRecurse
  rw [ReducedCombo.l1Weight_append]
  have hB0 : 0 ≤ B := by linarith
  have h1 : (ReducedCombo.bind (mergeCenteredGen S s g₁ g₂).1
      fun g' => recCall (pre ++ ⟨s, g'⟩ :: post)).l1Weight ≤ 3 * B :=
    (ReducedCombo.l1Weight_bind_le (mergeCenteredGen S s g₁ g₂).1
      (fun g' => recCall (pre ++ ⟨s, g'⟩ :: post)) fun t _ =>
      hrec _ (by simp; omega)).trans
      (mul_le_mul_of_nonneg_right (mergeCenteredGen_l1_fst S s g₁ g₂) hB0)
  have h2 : (ReducedCombo.bind (mergeCenteredGen S s g₁ g₂).2
      fun b => absorbBaseIntoNeighbors S recCall pre b post).l1Weight ≤ 2 * B :=
    (ReducedCombo.l1Weight_bind_le (mergeCenteredGen S s g₁ g₂).2
      (fun b => absorbBaseIntoNeighbors S recCall pre b post) fun t _ =>
      absorbBase_l1_le recCall pre t.2 post hB fun u hu => hrec u (by omega)).trans
      (mul_le_mul_of_nonneg_right (mergeCenteredGen_l1_snd S s g₁ g₂) hB0)
  linarith

private lemma absorbBase_valid {S : SymbolicAmalgSystem}
    (recCall : List (Sigma S.Gen) → ReducedCombo S)
    (pre : List (Sigma S.Gen)) (b : S.Base) (post : List (Sigma S.Gen))
    {maxLen maxDeg : ℕ}
    (hdeg : totalDeg S pre + S.degB b + totalDeg S post ≤ maxDeg)
    (hrec : ∀ u : List (Sigma S.Gen),
      u.length = pre.length + post.length →
      totalDeg S u ≤ totalDeg S pre + S.degB b + totalDeg S post →
      ValidReduced S maxLen maxDeg (recCall u)) :
    ValidReduced S maxLen maxDeg (absorbBaseIntoNeighbors S recCall pre b post) := by
  cases post with
  | cons p post' =>
    rcases p with ⟨s', h⟩
    simp only [absorbBaseIntoNeighbors]
    refine ValidReduced.bind _ _ fun t ht => ?_
    refine hrec _ (by simp) ?_
    have hdt := S.actL_deg s' b h t ht
    simp only [totalDeg_append, totalDeg_cons] at hdt ⊢
    omega
  | nil =>
    simp only [absorbBaseIntoNeighbors]
    cases hsp : splitInitLast pre with
    | none =>
      refine ⟨?_, (fun _ h => nomatch h), (fun _ h => nomatch h),
        (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
      intro t ht
      simp only [List.mem_singleton] at ht
      subst ht
      dsimp only
      omega
    | some p =>
      rcases p with ⟨pre', last⟩
      rcases last with ⟨s', h⟩
      have hpre : pre = pre' ++ [⟨s', h⟩] := splitInitLast_some pre pre' ⟨s', h⟩ hsp
      have hlen : pre'.length + 1 = pre.length := by
        rw [hpre, List.length_append, List.length_singleton]
      have hdpre : totalDeg S pre = totalDeg S pre' + S.degG s' h := by
        rw [hpre, totalDeg_append, totalDeg_cons, totalDeg_nil, add_zero]
      refine ValidReduced.bind _ _ fun t ht => ?_
      refine hrec _ (by simp [hlen]) ?_
      have hdt := S.actR_deg s' h b t ht
      simp only [totalDeg_append, totalDeg_cons, totalDeg_nil, add_zero] at hdt ⊢
      omega

private lemma mergeAndRecurse_valid {S : SymbolicAmalgSystem}
    (recCall : List (Sigma S.Gen) → ReducedCombo S)
    (pre : List (Sigma S.Gen)) (s : Side) (g₁ g₂ : S.Gen s) (post : List (Sigma S.Gen))
    {maxLen maxDeg : ℕ}
    (hdeg : totalDeg S pre + S.degG s g₁ + S.degG s g₂ + totalDeg S post ≤ maxDeg)
    (hrec : ∀ u : List (Sigma S.Gen),
      u.length ≤ pre.length + post.length + 1 →
      totalDeg S u ≤ totalDeg S pre + S.degG s g₁ + S.degG s g₂ + totalDeg S post →
      ValidReduced S maxLen maxDeg (recCall u)) :
    ValidReduced S maxLen maxDeg (mergeAndRecurse S recCall pre s g₁ g₂ post) := by
  unfold mergeAndRecurse
  refine ValidReduced.append ?_ ?_
  · refine ValidReduced.bind _ _ fun t ht => ?_
    refine hrec _ (by simp; omega) ?_
    have hdt := mergeCenteredGen_deg_fst S s g₁ g₂ t ht
    simp only [totalDeg_append, totalDeg_cons]
    omega
  · refine ValidReduced.bind _ _ fun t ht => ?_
    have hdt := mergeCenteredGen_deg_snd S s g₁ g₂ t ht
    refine absorbBase_valid recCall pre t.2 post (by omega) fun u hu hdu => ?_
    exact hrec u (by omega) (by omega)

private lemma contractCenteredFuel_evalTrace {S : SymbolicAmalgSystem} {A : Type*}
    [Ring A] [Algebra ℝ A] (R : Realization S A) (τ : A →ₗ[ℝ] ℝ)
    (htr : ∀ x y : A, τ (x * y) = τ (y * x)) :
    ∀ (fuel : ℕ) (w : List (Sigma S.Gen)), w.length ≤ fuel →
      evalTraceCombo R τ (contractCenteredFuel S fuel w) = τ (evalCenteredWord R w)
  | 0, w, hw => by
    have hw0 : w = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hw)
    subst hw0
    simp [contractCenteredFuel, evalTraceCombo, evalCenteredWord, R.evalB_one]
  | fuel + 1, [], _ => by
    simp [contractCenteredFuel, evalTraceCombo, evalCenteredWord, R.evalB_one]
  | fuel + 1, [x], _ => by
    simp [contractCenteredFuel, evalTraceCombo, evalCenteredWord]
  | fuel + 1, x :: y :: rest, hw => by
    simp only [contractCenteredFuel]
    cases hfind : findSameSide S (x :: y :: rest) with
    | some sp =>
      have hsp := findSameSide_some S (x :: y :: rest) sp hfind
      have hlen : sp.pre.length + sp.post.length + 1 ≤ fuel := by
        have := congrArg List.length hsp
        simp only [List.length_cons, List.length_append] at this hw
        omega
      rw [mergeAndRecurse_evalTrace R τ (contractCenteredFuel S fuel)
        sp.pre sp.side sp.g₁ sp.g₂ sp.post
        fun u hu => contractCenteredFuel_evalTrace R τ htr fuel u (hu.trans hlen), ← hsp]
    | none =>
      cases hlast : splitInitLast (y :: rest) with
      | none =>
        have := (splitInitLast_none_iff (y :: rest)).mp hlast
        cases this
      | some p =>
        rcases p with ⟨mid, last⟩
        have hmid := splitInitLast_some (y :: rest) mid last hlast
        dsimp only
        split_ifs with hs
        · have hlen : ([] : List (Sigma S.Gen)).length + mid.length + 1 ≤ fuel := by
            have := congrArg List.length hmid
            simp only [List.length_cons, List.length_append] at this hw
            simp only [List.length_nil]
            omega
          rw [mergeAndRecurse_evalTrace R τ (contractCenteredFuel S fuel)
            [] x.1 (hs.symm ▸ last.2) x.2 mid
            fun u hu => contractCenteredFuel_evalTrace R τ htr fuel u (hu.trans hlen)]
          rcases x with ⟨sx, gx⟩
          rcases last with ⟨sl, gl⟩
          dsimp only at hs
          subst hs
          rw [hmid]
          simp only [List.nil_append, evalCenteredWord_append, evalCenteredWord, mul_one]
          rw [← mul_assoc (evalCentered R sx gx),
            htr (evalCentered R sx gx * evalCenteredWord R mid) (evalCentered R sx gl), mul_assoc]
        · simp [evalTraceCombo]

/-- Exact tracial evaluation of `contractCentered` in any tracial realization `R`. -/
theorem contractCentered_evalTrace {S : SymbolicAmalgSystem} {A : Type*} [Ring A] [Algebra ℝ A]
    (R : Realization S A) (τ : A →ₗ[ℝ] ℝ) (htr : ∀ x y : A, τ (x * y) = τ (y * x))
    (w : List (Sigma S.Gen)) :
    evalTraceCombo R τ (contractCentered S w) = τ (evalCenteredWord R w) :=
  contractCenteredFuel_evalTrace R τ htr w.length w le_rfl

private lemma contractCenteredFuel_l1_le (S : SymbolicAmalgSystem) :
    ∀ (fuel : ℕ) (w : List (Sigma S.Gen)), w.length ≤ fuel →
      (contractCenteredFuel S fuel w).l1Weight ≤ (5 : ℝ) ^ fuel
  | 0, _, _ => by
    simp [contractCenteredFuel, ReducedCombo.l1Weight, l1Weight]
  | fuel + 1, [], _ => by
    simp only [contractCenteredFuel, ReducedCombo.l1Weight, l1Weight, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, abs_one, add_zero]
    exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 5)
  | fuel + 1, [x], _ => by
    simp only [contractCenteredFuel, ReducedCombo.l1Weight, l1Weight, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, abs_one, zero_add, add_zero]
    exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 5)
  | fuel + 1, x :: y :: rest, hw => by
    simp only [contractCenteredFuel]
    have hpow : (1 : ℝ) ≤ (5 : ℝ) ^ fuel := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 5)
    cases hfind : findSameSide S (x :: y :: rest) with
    | some sp =>
      have hsp := findSameSide_some S (x :: y :: rest) sp hfind
      have hlen : sp.pre.length + sp.post.length + 1 ≤ fuel := by
        have := congrArg List.length hsp
        simp only [List.length_cons, List.length_append] at this hw
        omega
      rw [pow_succ']
      exact mergeAndRecurse_l1_le (contractCenteredFuel S fuel) sp.pre sp.side sp.g₁ sp.g₂ sp.post
        hpow fun u hu => contractCenteredFuel_l1_le S fuel u (hu.trans hlen)
    | none =>
      cases hlast : splitInitLast (y :: rest) with
      | none =>
        have := (splitInitLast_none_iff (y :: rest)).mp hlast
        cases this
      | some p =>
        rcases p with ⟨mid, last⟩
        have hmid := splitInitLast_some (y :: rest) mid last hlast
        dsimp only
        split_ifs with hs
        · have hlen : ([] : List (Sigma S.Gen)).length + mid.length + 1 ≤ fuel := by
            have := congrArg List.length hmid
            simp only [List.length_cons, List.length_append] at this hw
            simp only [List.length_nil]
            omega
          rw [pow_succ']
          exact mergeAndRecurse_l1_le (contractCenteredFuel S fuel) [] x.1 (hs.symm ▸ last.2) x.2
            mid hpow fun u hu => contractCenteredFuel_l1_le S fuel u (hu.trans hlen)
        · simp only [ReducedCombo.l1Weight, l1Weight, List.map_cons, List.map_nil,
            List.sum_cons, List.sum_nil, abs_one, zero_add, add_zero]
          exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 5)

/-- Exponential `ℓ¹` bound `≤ 5 ^ w.length` for `contractCentered`. -/
theorem contractCentered_l1Weight_le (S : SymbolicAmalgSystem) (w : List (Sigma S.Gen)) :
    (contractCentered S w).l1Weight ≤ (5 : ℝ) ^ w.length :=
  contractCenteredFuel_l1_le S w.length w le_rfl

private lemma contractCenteredFuel_valid (S : SymbolicAmalgSystem) :
    ∀ (fuel : ℕ) (w : List (Sigma S.Gen)), w.length ≤ fuel →
      ValidReduced S w.length (totalDeg S w) (contractCenteredFuel S fuel w)
  | 0, w, hw => by
    have hw0 : w = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hw)
    subst hw0
    simp only [contractCenteredFuel]
    refine ⟨?_, (fun _ h => nomatch h), (fun _ h => nomatch h),
      (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
    intro t ht
    simp only [List.mem_singleton] at ht
    subst ht
    simp [S.degB_one]
  | fuel + 1, [], _ => by
    simp only [contractCenteredFuel]
    refine ⟨?_, (fun _ h => nomatch h), (fun _ h => nomatch h),
      (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
    intro t ht
    simp only [List.mem_singleton] at ht
    subst ht
    simp [S.degB_one]
  | fuel + 1, [x], _ => by
    simp only [contractCenteredFuel]
    refine ⟨(fun _ h => nomatch h), ?_, (fun _ h => nomatch h),
      (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
    intro t ht
    simp only [List.mem_singleton] at ht
    subst ht
    simp
  | fuel + 1, x :: y :: rest, hw => by
    simp only [contractCenteredFuel]
    cases hfind : findSameSide S (x :: y :: rest) with
    | some sp =>
      have hsp := findSameSide_some S (x :: y :: rest) sp hfind
      have hlen_eq : (x :: y :: rest).length = sp.pre.length + sp.post.length + 2 := by
        have := congrArg List.length hsp
        simp only [List.length_cons, List.length_append, List.length_nil] at this ⊢
        omega
      have hdeg_eq : totalDeg S (x :: y :: rest) =
          totalDeg S sp.pre + S.degG sp.side sp.g₁ + S.degG sp.side sp.g₂ + totalDeg S sp.post := by
        have := congrArg (totalDeg S) hsp
        simp only [totalDeg_append, totalDeg_cons, totalDeg_nil, add_zero] at this ⊢
        omega
      refine mergeAndRecurse_valid (contractCenteredFuel S fuel) sp.pre sp.side sp.g₁ sp.g₂ sp.post
        (by omega) fun u hu hdu => ?_
      exact (contractCenteredFuel_valid S fuel u (by omega)).mono (by omega) (by omega)
    | none =>
      have halt : IsAlternating (x :: y :: rest) := findSameSide_none S (x :: y :: rest) hfind
      cases hlast : splitInitLast (y :: rest) with
      | none =>
        have := (splitInitLast_none_iff (y :: rest)).mp hlast
        cases this
      | some p =>
        rcases p with ⟨mid, last⟩
        have hmid := splitInitLast_some (y :: rest) mid last hlast
        dsimp only
        split_ifs with hs
        · have hlen_eq : (x :: y :: rest).length = mid.length + 2 := by
            have := congrArg List.length hmid
            simp only [List.length_cons, List.length_append, List.length_nil] at this ⊢
            omega
          have hdeg_eq : totalDeg S (x :: y :: rest) =
              S.degG x.1 x.2 + totalDeg S mid + S.degG last.1 last.2 := by
            have := congrArg (totalDeg S) hmid
            simp only [totalDeg_cons, totalDeg_append, totalDeg_nil, add_zero] at this ⊢
            omega
          rcases x with ⟨sx, gx⟩
          rcases last with ⟨sl, gl⟩
          dsimp only at hs hdeg_eq
          subst hs
          refine mergeAndRecurse_valid (contractCenteredFuel S fuel) [] sx gl gx mid
            (by rw [hdeg_eq, totalDeg_nil]; omega) fun u hu hdu => ?_
          simp only [List.length_nil, zero_add] at hu
          simp only [totalDeg_nil, zero_add] at hdu
          exact (contractCenteredFuel_valid S fuel u (by omega)).mono (by omega) (by omega)
        · refine ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), ?_, ?_, ?_⟩
          · intro t ht
            simp only [List.mem_singleton] at ht
            subst ht
            exact ⟨halt, x, mid, last, by rw [hmid], hs⟩
          · intro t ht
            simp only [List.mem_singleton] at ht
            subst ht
            exact le_rfl
          · intro t ht
            simp only [List.mem_singleton] at ht
            subst ht
            exact le_rfl

/-- Validity (degree bounds, length bounds, and cyclic alternation) of `contractCentered`. -/
theorem contractCentered_valid (S : SymbolicAmalgSystem) (w : List (Sigma S.Gen)) :
    ValidReduced S w.length (totalDeg S w) (contractCentered S w) :=
  contractCenteredFuel_valid S w.length w le_rfl

/-- Step 1 of `paper.tex:1318-1319`: split a raw word of length `r` into base elements
(`Sum.inl b`) and centered words (`Sum.inr u`), absorbing base factors via bimodularity at
total `ℓ¹` cost `≤ 2 ^ r`. -/
def expandRaw (S : SymbolicAmalgSystem) :
    List (Sigma S.Gen) → List (ℝ × Sum S.Base (List (Sigma S.Gen)))
  | [] => [(1, Sum.inl S.oneB)]
  | ⟨s, g⟩ :: rest =>
    bindCombo (expandRaw S rest) fun item =>
      let centeredBranch : List (ℝ × Sum S.Base (List (Sigma S.Gen))) :=
        match item with
        | Sum.inl b => (S.actR s g b).map fun t => (t.1, Sum.inr [⟨s, t.2⟩])
        | Sum.inr u => [(1, Sum.inr (⟨s, g⟩ :: u))]
      let baseBranch : List (ℝ × Sum S.Base (List (Sigma S.Gen))) :=
        bindCombo (S.expSide s g) fun b₀ =>
          match item with
          | Sum.inl b => (S.mulB b₀ b).map fun t => (t.1, Sum.inl t.2)
          | Sum.inr [] => [(1, Sum.inl b₀)]
          | Sum.inr (⟨s', h⟩ :: u') =>
            (S.actL s' b₀ h).map fun t => (t.1, Sum.inr (⟨s', t.2⟩ :: u'))
      centeredBranch ++ baseBranch

/-- Evaluate a `Sum S.Base (List (Sigma S.Gen))` term in a realization `R`. -/
def evalRawItem {S : SymbolicAmalgSystem} {A : Type*} [Ring A] [Algebra ℝ A]
    (R : Realization S A) : Sum S.Base (List (Sigma S.Gen)) → A
  | Sum.inl b => R.evalB b
  | Sum.inr u => evalCenteredWord R u

private lemma l1Weight_map_snd {α β : Type*} (L : List (ℝ × α)) (f : α → β) :
    l1Weight (L.map fun t => (t.1, f t.2)) = l1Weight L := by
  induction L with
  | nil => rfl
  | cons t ts ih => simp [l1Weight_cons, ih]

private lemma evalLin_map_snd {α β A : Type*} [AddCommMonoid A] [Module ℝ A]
    (g : β → A) (f : α → β) (L : List (ℝ × α)) :
    evalLin g (L.map fun t => (t.1, f t.2)) = evalLin (fun a => g (f a)) L := by
  induction L with
  | nil => rfl
  | cons t ts ih => simp [evalLin_cons, ih]

/-- Exact algebraic evaluation of `expandRaw` in any realization `R` (without traciality). -/
theorem expandRaw_eval {S : SymbolicAmalgSystem} {A : Type*} [Ring A] [Algebra ℝ A]
    (R : Realization S A) (w : List (Sigma S.Gen)) :
    evalLin (evalRawItem R) (expandRaw S w) = evalRaw R w := by
  induction w with
  | nil =>
    simp [expandRaw, evalRaw, evalLin, evalRawItem, R.evalB_one]
  | cons x rest ih =>
    rcases x with ⟨s, g⟩
    rw [expandRaw, evalLin_bindCombo, evalRaw, ← ih, evalLin_mul_left]
    refine evalLin_congr fun t _ => ?_
    rw [evalLin_append]
    have hsplit : R.evalG s g = evalCentered R s g + evalExp R s g := by
      rw [evalCentered, sub_add_cancel]
    rw [hsplit, add_mul]
    congr 1
    · cases t.2 with
      | inl b =>
        dsimp only
        rw [evalLin_map_snd (evalRawItem R) (fun h' => Sum.inr [⟨s, h'⟩])]
        simp only [evalRawItem, evalCenteredWord, mul_one]
        exact (evalCentered_mul_evalB R s g b).symm
      | inr u =>
        simp [evalLin, evalRawItem, evalCenteredWord]
    · rw [evalLin_bindCombo, evalExp, evalLin_mul_right]
      refine evalLin_congr fun b₀ _ => ?_
      cases t.2 with
      | inl b =>
        dsimp only
        rw [evalLin_map_snd]
        exact (R.eval_mulB b₀.2 b).symm
      | inr u =>
        cases u with
        | nil => simp [evalLin, evalRawItem, evalCenteredWord]
        | cons u0 u' =>
          rcases u0 with ⟨s', h⟩
          dsimp only
          rw [evalLin_map_snd (evalRawItem R) (fun h' => Sum.inr (⟨s', h'⟩ :: u'))]
          simp only [evalRawItem, evalCenteredWord]
          rw [← mul_assoc, evalB_mul_evalCentered R s' b₀.2 h, evalLin_mul_right]

/-- Exponential `ℓ¹` bound `≤ 2 ^ w.length` for `expandRaw` (`paper.tex:1318`). -/
theorem expandRaw_l1Weight_le (S : SymbolicAmalgSystem) (w : List (Sigma S.Gen)) :
    l1Weight (expandRaw S w) ≤ (2 : ℝ) ^ w.length := by
  induction w with
  | nil => simp [expandRaw, l1Weight]
  | cons x rest ih =>
    rcases x with ⟨s, g⟩
    rw [expandRaw, List.length_cons, pow_succ]
    refine (l1Weight_bindCombo_le _ _ 2 fun t _ => ?_).trans
      (mul_le_mul_of_nonneg_right ih (by norm_num))
    rw [l1Weight_append]
    have h1 : l1Weight (match t.2 with
        | Sum.inl b =>
          (S.actR s g b).map fun u =>
            (u.1, (Sum.inr [⟨s, u.2⟩] : Sum S.Base (List (Sigma S.Gen))))
        | Sum.inr u =>
          [(1, (Sum.inr (⟨s, g⟩ :: u) : Sum S.Base (List (Sigma S.Gen))))]) ≤ 1 := by
      cases t.2 with
      | inl b =>
        dsimp only
        rw [l1Weight_map_snd (S.actR s g b)
          (fun h' => (Sum.inr [⟨s, h'⟩] : Sum S.Base (List (Sigma S.Gen))))]
        exact S.actR_l1 s g b
      | inr u => simp [l1Weight]
    have h2 : l1Weight (bindCombo (S.expSide s g) fun b₀ =>
        match t.2 with
        | Sum.inl b => (S.mulB b₀ b).map fun u => (u.1, Sum.inl u.2)
        | Sum.inr [] => [(1, Sum.inl b₀)]
        | Sum.inr (⟨s', h⟩ :: u') =>
          (S.actL s' b₀ h).map fun u => (u.1, Sum.inr (⟨s', u.2⟩ :: u'))) ≤ 1 := by
      refine (l1Weight_bindCombo_le _ _ 1 fun b₀ _ => ?_).trans ?_
      · cases t.2 with
        | inl b => dsimp only; rw [l1Weight_map_snd]; exact S.mulB_l1 b₀.2 b
        | inr u =>
          cases u with
          | nil => simp [l1Weight]
          | cons u0 u' =>
            rcases u0 with ⟨s', h⟩
            dsimp only
            rw [l1Weight_map_snd (S.actL s' b₀.2 h)
              (fun h' => (Sum.inr (⟨s', h'⟩ :: u') : Sum S.Base (List (Sigma S.Gen))))]
            exact S.actL_l1 s' b₀.2 h
      · rw [mul_one]
        exact S.expSide_l1 s g
    linarith

/-- Length and total-degree bounds for every item emitted by `expandRaw`. -/
theorem expandRaw_bounds (S : SymbolicAmalgSystem) (w : List (Sigma S.Gen)) :
    ∀ t ∈ expandRaw S w,
      match t.2 with
      | Sum.inl b => S.degB b ≤ totalDeg S w
      | Sum.inr u => u.length ≤ w.length ∧ totalDeg S u ≤ totalDeg S w := by
  induction w with
  | nil =>
    intro t ht
    simp only [expandRaw, List.mem_singleton] at ht
    subst ht
    simp [S.degB_one]
  | cons x rest ih =>
    rcases x with ⟨s, g⟩
    intro t ht
    rw [expandRaw, mem_bindCombo] at ht
    rcases ht with ⟨item, hitem, v, hv, rfl⟩
    have hprev := ih item hitem
    rw [List.mem_append] at hv
    rcases hv with hc | hb
    · cases h2 : item.2 with
      | inl b =>
        rw [h2] at hc hprev
        rcases List.mem_map.mp hc with ⟨u, hu, rfl⟩
        have hdu := S.actR_deg s g b u hu
        dsimp only at hdu ⊢
        exact ⟨by simp, by simp; omega⟩
      | inr u =>
        rw [h2] at hc hprev
        simp only [List.mem_singleton] at hc
        subst hc
        dsimp only
        exact ⟨by simp; omega, by simp; omega⟩
    · rw [mem_bindCombo] at hb
      rcases hb with ⟨b₀, hb₀, u, hu, rfl⟩
      have hdb₀ := S.expSide_deg s g b₀ hb₀
      cases h2 : item.2 with
      | inl b =>
        rw [h2] at hu hprev
        rcases List.mem_map.mp hu with ⟨z, hz, rfl⟩
        have hdz := S.mulB_deg b₀.2 b z hz
        dsimp only at hdz ⊢
        simp only [totalDeg_cons]
        omega
      | inr w' =>
        rw [h2] at hu hprev
        cases w' with
        | nil =>
          simp only [List.mem_singleton] at hu
          subst hu
          dsimp only
          simp only [totalDeg_cons]
          omega
        | cons u0 u' =>
          rcases u0 with ⟨s', h⟩
          rcases List.mem_map.mp hu with ⟨z, hz, rfl⟩
          have hdz := S.actL_deg s' b₀.2 h z hz
          dsimp only at hdz ⊢
          simp only [List.length_cons, totalDeg_cons] at hprev ⊢
          exact ⟨by omega, by omega⟩

/-- Full symbolic reduction of any raw word `w` into base marginals, single centered generators,
and cyclically alternating centered words (`paper.tex:1317-1322`). -/
def reduceRawWord (S : SymbolicAmalgSystem) (w : List (Sigma S.Gen)) : ReducedCombo S :=
  ReducedCombo.bind (expandRaw S w) fun item =>
    match item with
    | Sum.inl b => ⟨[(1, b)], [], []⟩
    | Sum.inr u => contractCentered S u

/-- Exact trace identity for `reduceRawWord` in any tracial realization `R` of `S`. -/
theorem reduceRawWord_evalTrace {S : SymbolicAmalgSystem} {A : Type*} [Ring A] [Algebra ℝ A]
    (R : Realization S A) (τ : A →ₗ[ℝ] ℝ) (htr : ∀ x y : A, τ (x * y) = τ (y * x))
    (w : List (Sigma S.Gen)) :
    τ (evalRaw R w) = evalTraceCombo R τ (reduceRawWord S w) := by
  rw [reduceRawWord, evalTraceCombo_bind, ← expandRaw_eval R w, map_evalLin, evalLin_real_eq_sum]
  congr 1
  refine List.map_congr_left fun t _ => congrArg (t.1 * ·) ?_
  cases t.2 with
  | inl b => simp [evalTraceCombo, evalRawItem]
  | inr u => exact (contractCentered_evalTrace R τ htr u).symm

/-- Exponential `ℓ¹` coefficient bound `≤ 10 ^ w.length` for `reduceRawWord`. -/
theorem reduceRawWord_l1Weight_le (S : SymbolicAmalgSystem) (w : List (Sigma S.Gen)) :
    (reduceRawWord S w).l1Weight ≤ (10 : ℝ) ^ w.length := by
  rw [reduceRawWord]
  have h5 : (1 : ℝ) ≤ (5 : ℝ) ^ w.length := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 5)
  have hbind : (ReducedCombo.bind (expandRaw S w) fun item =>
      match item with
      | Sum.inl b => ⟨[(1, b)], [], []⟩
      | Sum.inr u => contractCentered S u).l1Weight ≤
        l1Weight (expandRaw S w) * (5 : ℝ) ^ w.length := by
    refine ReducedCombo.l1Weight_bind_le _ _ fun t ht => ?_
    have hb := expandRaw_bounds S w t ht
    cases h2 : t.2 with
    | inl b =>
      simpa [ReducedCombo.l1Weight, l1Weight] using h5
    | inr u =>
      rw [h2] at hb
      exact (contractCentered_l1Weight_le S u).trans
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 5) hb.1)
  refine hbind.trans ?_
  calc l1Weight (expandRaw S w) * (5 : ℝ) ^ w.length
      ≤ (2 : ℝ) ^ w.length * (5 : ℝ) ^ w.length :=
        mul_le_mul_of_nonneg_right (expandRaw_l1Weight_le S w) (by positivity)
    _ = (10 : ℝ) ^ w.length := by
        rw [← mul_pow]
        norm_num

/-- Validity (degree bounds, length bounds, and cyclic alternation) of `reduceRawWord`. -/
theorem reduceRawWord_valid (S : SymbolicAmalgSystem) (w : List (Sigma S.Gen)) :
    ValidReduced S w.length (totalDeg S w) (reduceRawWord S w) := by
  rw [reduceRawWord]
  refine ValidReduced.bind _ _ fun t ht => ?_
  have hb := expandRaw_bounds S w t ht
  cases h2 : t.2 with
  | inl b =>
    rw [h2] at hb
    dsimp only at hb ⊢
    refine ⟨?_, (fun _ h => nomatch h), (fun _ h => nomatch h),
      (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
    intro u hu
    simp only [List.mem_singleton] at hu
    subst hu
    exact hb
  | inr u =>
    rw [h2] at hb
    dsimp only at hb ⊢
    exact (contractCentered_valid S u).mono hb.1 hb.2

/-- Amalgamated trace comparison theorem separating base marginal error (`ε_base`),
single-centered error (`ε_single`), and cyclically alternating centered word error (`ε_alt`). -/
theorem abs_trace_sub_model_le_of_centering {S : SymbolicAmalgSystem}
    {Aq Amod : Type*} [Ring Aq] [Algebra ℝ Aq] [Ring Amod] [Algebra ℝ Amod]
    (Rq : Realization S Aq) (τq : Aq →ₗ[ℝ] ℝ) (htrq : ∀ x y, τq (x * y) = τq (y * x))
    (Rmod : Realization S Amod) (τmod : Amod →ₗ[ℝ] ℝ)
    (htrmod : ∀ x y, τmod (x * y) = τmod (y * x))
    (hmod_single : ∀ (s : Side) (g : S.Gen s), τmod (evalCentered Rmod s g) = 0)
    (hmod_free : ∀ u : List (Sigma S.Gen), IsCyclicallyAlternating u →
      τmod (evalCenteredWord Rmod u) = 0)
    (w : List (Sigma S.Gen))
    {ε_base ε_single ε_alt : ℝ} (hεb : 0 ≤ ε_base) (hεs : 0 ≤ ε_single) (hεa : 0 ≤ ε_alt)
    (hbase : ∀ b : S.Base, S.degB b ≤ totalDeg S w →
      |τq (Rq.evalB b) - τmod (Rmod.evalB b)| ≤ ε_base)
    (hsingle : ∀ (s : Side) (g : S.Gen s), S.degG s g ≤ totalDeg S w →
      |τq (evalCentered Rq s g)| ≤ ε_single)
    (halt : ∀ u : List (Sigma S.Gen),
      IsCyclicallyAlternating u → u.length ≤ w.length → totalDeg S u ≤ totalDeg S w →
      |τq (evalCenteredWord Rq u)| ≤ ε_alt) :
    |τq (evalRaw Rq w) - τmod (evalRaw Rmod w)| ≤
      (10 : ℝ) ^ w.length * (ε_base + ε_single + ε_alt) := by
  set rc := reduceRawWord S w
  have hval : ValidReduced S w.length (totalDeg S w) rc := reduceRawWord_valid S w
  have hl1 : rc.l1Weight ≤ (10 : ℝ) ^ w.length := reduceRawWord_l1Weight_le S w
  rw [reduceRawWord_evalTrace Rq τq htrq w, reduceRawWord_evalTrace Rmod τmod htrmod w]
  have hmod_s : (rc.singleCentered.map fun t =>
      t.1 * τmod (evalCentered Rmod t.2.1 t.2.2)).sum = 0 := by
    have h0 : ∀ L : List (ℝ × Sigma S.Gen),
        (L.map fun t => t.1 * τmod (evalCentered Rmod t.2.1 t.2.2)).sum = 0 := fun L => by
      induction L with
      | nil => rfl
      | cons t ts _ => simp [hmod_single]
    exact h0 rc.singleCentered
  have hmod_a : (rc.altWords.map fun t =>
      t.1 * τmod (evalCenteredWord Rmod t.2)).sum = 0 := by
    have h0 : ∀ L : List (ℝ × List (Sigma S.Gen)),
        (∀ t ∈ L, IsCyclicallyAlternating t.2) →
        (L.map fun t => t.1 * τmod (evalCenteredWord Rmod t.2)).sum = 0 := fun L hL => by
      induction L with
      | nil => rfl
      | cons t ts ih =>
        simp only [List.map_cons, List.sum_cons, hmod_free t.2 (hL t (by simp)), mul_zero,
          zero_add]
        exact ih fun x hx => hL x (by simp [hx])
    exact h0 rc.altWords hval.alt_cyc
  have hdiff_base :
      (rc.baseTerms.map fun t => t.1 * τq (Rq.evalB t.2)).sum -
        (rc.baseTerms.map fun t => t.1 * τmod (Rmod.evalB t.2)).sum =
      (rc.baseTerms.map fun t => t.1 * (τq (Rq.evalB t.2) - τmod (Rmod.evalB t.2))).sum := by
    have hsub : ∀ L : List (ℝ × S.Base),
        (L.map fun t => t.1 * τq (Rq.evalB t.2)).sum -
          (L.map fun t => t.1 * τmod (Rmod.evalB t.2)).sum =
        (L.map fun t => t.1 * (τq (Rq.evalB t.2) - τmod (Rmod.evalB t.2))).sum := fun L => by
      induction L with
      | nil => simp
      | cons t ts ih =>
        simp only [List.map_cons, List.sum_cons] at ih ⊢
        linarith
    exact hsub rc.baseTerms
  have hrew : evalTraceCombo Rq τq rc - evalTraceCombo Rmod τmod rc =
      ((rc.baseTerms.map fun t => t.1 * (τq (Rq.evalB t.2) - τmod (Rmod.evalB t.2))).sum +
        (rc.singleCentered.map fun t => t.1 * τq (evalCentered Rq t.2.1 t.2.2)).sum) +
        (rc.altWords.map fun t => t.1 * τq (evalCenteredWord Rq t.2)).sum := by
    unfold evalTraceCombo
    rw [hmod_s, hmod_a]
    linarith [hdiff_base]
  rw [hrew]
  have hb_le :
      |(rc.baseTerms.map fun t => t.1 * (τq (Rq.evalB t.2) - τmod (Rmod.evalB t.2))).sum| ≤
        l1Weight rc.baseTerms * ε_base :=
    abs_sum_weighted_le rc.baseTerms (fun b => τq (Rq.evalB b) - τmod (Rmod.evalB b))
      fun t ht => hbase t.2 (hval.base_deg t ht)
  have hs_le :
      |(rc.singleCentered.map fun t => t.1 * τq (evalCentered Rq t.2.1 t.2.2)).sum| ≤
        l1Weight rc.singleCentered * ε_single :=
    abs_sum_weighted_le rc.singleCentered (fun x => τq (evalCentered Rq x.1 x.2))
      fun t ht => hsingle t.2.1 t.2.2 (hval.single_deg t ht)
  have ha_le :
      |(rc.altWords.map fun t => t.1 * τq (evalCenteredWord Rq t.2)).sum| ≤
        l1Weight rc.altWords * ε_alt :=
    abs_sum_weighted_le rc.altWords (fun u => τq (evalCenteredWord Rq u))
      fun t ht => halt t.2 (hval.alt_cyc t ht) (hval.alt_len t ht) (hval.alt_deg t ht)
  have htri :
      |((rc.baseTerms.map fun t => t.1 * (τq (Rq.evalB t.2) - τmod (Rmod.evalB t.2))).sum +
          (rc.singleCentered.map fun t => t.1 * τq (evalCentered Rq t.2.1 t.2.2)).sum) +
          (rc.altWords.map fun t => t.1 * τq (evalCenteredWord Rq t.2)).sum| ≤
        l1Weight rc.baseTerms * ε_base + l1Weight rc.singleCentered * ε_single +
          l1Weight rc.altWords * ε_alt :=
    ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hb_le hs_le)) ha_le))
  refine htri.trans ?_
  have h1 : l1Weight rc.baseTerms * ε_base ≤ l1Weight rc.baseTerms * (ε_base + ε_single + ε_alt) :=
    mul_le_mul_of_nonneg_left (by linarith) (l1Weight_nonneg _)
  have h2 : l1Weight rc.singleCentered * ε_single ≤
      l1Weight rc.singleCentered * (ε_base + ε_single + ε_alt) :=
    mul_le_mul_of_nonneg_left (by linarith) (l1Weight_nonneg _)
  have h3 : l1Weight rc.altWords * ε_alt ≤ l1Weight rc.altWords * (ε_base + ε_single + ε_alt) :=
    mul_le_mul_of_nonneg_left (by linarith) (l1Weight_nonneg _)
  have hsum : l1Weight rc.baseTerms * (ε_base + ε_single + ε_alt) +
      l1Weight rc.singleCentered * (ε_base + ε_single + ε_alt) +
      l1Weight rc.altWords * (ε_base + ε_single + ε_alt) =
      rc.l1Weight * (ε_base + ε_single + ε_alt) := by
    unfold ReducedCombo.l1Weight
    ring
  calc l1Weight rc.baseTerms * ε_base + l1Weight rc.singleCentered * ε_single +
        l1Weight rc.altWords * ε_alt
      ≤ rc.l1Weight * (ε_base + ε_single + ε_alt) := by linarith
    _ ≤ (10 : ℝ) ^ w.length * (ε_base + ε_single + ε_alt) :=
        mul_le_mul_of_nonneg_right hl1 (by linarith)

/-- Amalgamated trace comparison theorem from marginal convergence (`lem:marginal`) and
centered cyclically alternating word decay (`lem:center`) alone. -/
theorem abs_trace_sub_model_le_of_marginal_and_alt {S : SymbolicAmalgSystem}
    {Aq Amod : Type*} [Ring Aq] [Algebra ℝ Aq] [Ring Amod] [Algebra ℝ Amod]
    (Rq : Realization S Aq) (τq : Aq →ₗ[ℝ] ℝ) (htrq : ∀ x y, τq (x * y) = τq (y * x))
    (Rmod : Realization S Amod) (τmod : Amod →ₗ[ℝ] ℝ)
    (htrmod : ∀ x y, τmod (x * y) = τmod (y * x))
    (hmod_single : ∀ (s : Side) (g : S.Gen s), τmod (evalCentered Rmod s g) = 0)
    (hmod_free : ∀ u : List (Sigma S.Gen), IsCyclicallyAlternating u →
      τmod (evalCenteredWord Rmod u) = 0)
    (w : List (Sigma S.Gen))
    {ε_marg ε_alt : ℝ} (hεm : 0 ≤ ε_marg) (hεa : 0 ≤ ε_alt)
    (hbase : ∀ b : S.Base, S.degB b ≤ totalDeg S w →
      |τq (Rq.evalB b) - τmod (Rmod.evalB b)| ≤ ε_marg)
    (hgen : ∀ (s : Side) (g : S.Gen s), S.degG s g ≤ totalDeg S w →
      |τq (Rq.evalG s g) - τmod (Rmod.evalG s g)| ≤ ε_marg)
    (halt : ∀ u : List (Sigma S.Gen),
      IsCyclicallyAlternating u → u.length ≤ w.length → totalDeg S u ≤ totalDeg S w →
      |τq (evalCenteredWord Rq u)| ≤ ε_alt) :
    |τq (evalRaw Rq w) - τmod (evalRaw Rmod w)| ≤
      3 * (10 : ℝ) ^ w.length * (ε_marg + ε_alt) := by
  have hsingle : ∀ (s : Side) (g : S.Gen s), S.degG s g ≤ totalDeg S w →
      |τq (evalCentered Rq s g)| ≤ 2 * ε_marg := by
    intro s g hdg
    have h0 := hmod_single s g
    have hdiff : τq (evalCentered Rq s g) =
        (τq (Rq.evalG s g) - τmod (Rmod.evalG s g)) -
          (τq (evalExp Rq s g) - τmod (evalExp Rmod s g)) := by
      have hq : τq (evalCentered Rq s g) = τq (Rq.evalG s g) - τq (evalExp Rq s g) := by
        rw [evalCentered, map_sub]
      have hm : τmod (evalCentered Rmod s g) = τmod (Rmod.evalG s g) - τmod (evalExp Rmod s g) := by
        rw [evalCentered, map_sub]
      linarith
    have hexp_diff : τq (evalExp Rq s g) - τmod (evalExp Rmod s g) =
        ((S.expSide s g).map fun t => t.1 * (τq (Rq.evalB t.2) - τmod (Rmod.evalB t.2))).sum := by
      rw [evalExp, evalExp, map_evalLin, map_evalLin, evalLin_real_eq_sum, evalLin_real_eq_sum]
      have hsub : ∀ L : List (ℝ × S.Base),
          (L.map fun t => t.1 * τq (Rq.evalB t.2)).sum -
            (L.map fun t => t.1 * τmod (Rmod.evalB t.2)).sum =
          (L.map fun t => t.1 * (τq (Rq.evalB t.2) - τmod (Rmod.evalB t.2))).sum := fun L => by
        induction L with
        | nil => simp
        | cons t ts ih =>
          simp only [List.map_cons, List.sum_cons] at ih ⊢
          linarith
      exact hsub (S.expSide s g)
    have hexp_le : |τq (evalExp Rq s g) - τmod (evalExp Rmod s g)| ≤ ε_marg := by
      rw [hexp_diff]
      refine (abs_sum_weighted_le (S.expSide s g)
        (fun b => τq (Rq.evalB b) - τmod (Rmod.evalB b)) fun t ht =>
          hbase t.2 ((S.expSide_deg s g t ht).trans hdg)).trans ?_
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (S.expSide_l1 s g) hεm
    rw [hdiff]
    exact (abs_sub _ _).trans (by linarith [hgen s g hdg, hexp_le])
  have hcmp := abs_trace_sub_model_le_of_centering Rq τq htrq Rmod τmod htrmod
    hmod_single hmod_free w hεm (by linarith : 0 ≤ 2 * ε_marg) hεa hbase hsingle halt
  refine hcmp.trans ?_
  have h10 : 0 ≤ (10 : ℝ) ^ w.length := by positivity
  nlinarith

end AmalgamatedCenteringEngine

/-! ## Section 3: Free-model moment identity and Row 5 (`0.68634297`) bridge -/

section QuartetRow5Bridge

local notation "M₆" => quartetConcreteModel
local notation "β₆" => (Quartet.qParamBeta : ℝ)

/-- Uniqueness of Laurent / Stieltjes power series coefficients at infinity: if two real sequences
`a, b` are absolutely summable at some `t₀ > 0` and their Stieltjes series agree for all
sufficiently large `w`, then `a k = b k` for every `k`. -/
theorem eq_of_tsum_inv_pow_eventually_eq {a b : ℕ → ℝ} {t₀ : ℝ} (ht₀ : 0 < t₀)
    (ha : Summable fun k : ℕ => |a k| * t₀ ^ k)
    (hb : Summable fun k : ℕ => |b k| * t₀ ^ k)
    (heq : ∀ᶠ w : ℝ in atTop,
      (∑' k : ℕ, a k * w⁻¹ ^ (k + 1)) = ∑' k : ℕ, b k * w⁻¹ ^ (k + 1)) :
    ∀ k : ℕ, a k = b k := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_contra hneq
    set δ : ℝ := |a n - b n|
    have hδ : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr hneq)
    have ha_tail : Summable fun m : ℕ => |a (m + (n + 1))| * t₀ ^ m := by
      have h1 := ((summable_nat_add_iff (n + 1)).mpr ha).div_const (t₀ ^ (n + 1))
      refine h1.congr fun m => ?_
      rw [pow_add, ← mul_assoc, mul_div_cancel_right₀ _ (pow_pos ht₀ (n + 1)).ne']
    have hb_tail : Summable fun m : ℕ => |b (m + (n + 1))| * t₀ ^ m := by
      have h1 := ((summable_nat_add_iff (n + 1)).mpr hb).div_const (t₀ ^ (n + 1))
      refine h1.congr fun m => ?_
      rw [pow_add, ← mul_assoc, mul_div_cancel_right₀ _ (pow_pos ht₀ (n + 1)).ne']
    set Ca : ℝ := ∑' m : ℕ, |a (m + (n + 1))| * t₀ ^ m
    set Cb : ℝ := ∑' m : ℕ, |b (m + (n + 1))| * t₀ ^ m
    have hCa : 0 ≤ Ca := tsum_nonneg fun _ => by positivity
    have hCb : 0 ≤ Cb := tsum_nonneg fun _ => by positivity
    obtain ⟨W, hW⟩ := eventually_atTop.mp heq
    set w : ℝ := max (max W (t₀⁻¹ + 1)) ((Ca + Cb + 1) / δ + 1)
    have hwW : W ≤ w := le_trans (le_max_left _ _) (le_max_left _ _)
    have hw_inv : t₀⁻¹ < w := by
      have h1 : t₀⁻¹ + 1 ≤ w := le_trans (le_max_right _ _) (le_max_left _ _)
      linarith
    have hw_pos : 0 < w := lt_trans (inv_pos.mpr ht₀) hw_inv
    set t : ℝ := w⁻¹
    have ht_pos : 0 < t := inv_pos.mpr hw_pos
    have ht_le : t ≤ t₀ := by
      have h1 : w⁻¹ ≤ (t₀⁻¹)⁻¹ := inv_anti₀ (inv_pos.mpr ht₀) hw_inv.le
      rwa [inv_inv] at h1
    have ht_small : t * (Ca + Cb) < δ := by
      have h1 : (Ca + Cb + 1) / δ < w := by
        have := le_max_right (max W (t₀⁻¹ + 1)) ((Ca + Cb + 1) / δ + 1)
        linarith
      have h2 : Ca + Cb < w * δ := by
        have := (div_lt_iff₀ hδ).mp h1
        linarith
      have h3 := mul_lt_mul_of_pos_left h2 ht_pos
      simpa only [t, ← mul_assoc, inv_mul_cancel₀ hw_pos.ne', one_mul] using h3
    have ha_t : Summable fun k : ℕ => a k * t ^ (k + 1) := by
      refine (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
        (ha.mul_left t)).of_norm
      calc ‖a k * t ^ (k + 1)‖
          = t * (|a k| * t ^ k) := by
            rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos ht_pos, pow_succ]
            ring
        _ ≤ t * (|a k| * t₀ ^ k) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht_pos.le ht_le k) (abs_nonneg _))
              ht_pos.le
    have hb_t : Summable fun k : ℕ => b k * t ^ (k + 1) := by
      refine (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
        (hb.mul_left t)).of_norm
      calc ‖b k * t ^ (k + 1)‖
          = t * (|b k| * t ^ k) := by
            rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos ht_pos, pow_succ]
            ring
        _ ≤ t * (|b k| * t₀ ^ k) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht_pos.le ht_le k) (abs_nonneg _))
              ht_pos.le
    have hEqW := hW w hwW
    change (∑' k : ℕ, a k * t ^ (k + 1)) = ∑' k : ℕ, b k * t ^ (k + 1) at hEqW
    rw [← ha_t.sum_add_tsum_nat_add n, ← hb_t.sum_add_tsum_nat_add n] at hEqW
    have hpre : ∑ j ∈ Finset.range n, a j * t ^ (j + 1) =
        ∑ j ∈ Finset.range n, b j * t ^ (j + 1) :=
      Finset.sum_congr rfl fun j hj => by rw [ih j (Finset.mem_range.mp hj)]
    rw [hpre] at hEqW
    have hshift : (∑' m : ℕ, a (m + n) * t ^ (m + n + 1)) =
        ∑' m : ℕ, b (m + n) * t ^ (m + n + 1) := add_left_cancel hEqW
    have hfac_a : (∑' m : ℕ, a (m + n) * t ^ (m + n + 1)) =
        t ^ (n + 1) * ∑' m : ℕ, a (m + n) * t ^ m := by
      rw [← tsum_mul_left]
      refine tsum_congr fun m => ?_
      rw [show m + n + 1 = (n + 1) + m by omega, pow_add]
      ring
    have hfac_b : (∑' m : ℕ, b (m + n) * t ^ (m + n + 1)) =
        t ^ (n + 1) * ∑' m : ℕ, b (m + n) * t ^ m := by
      rw [← tsum_mul_left]
      refine tsum_congr fun m => ?_
      rw [show m + n + 1 = (n + 1) + m by omega, pow_add]
      ring
    rw [hfac_a, hfac_b] at hshift
    have hcancel : (∑' m : ℕ, a (m + n) * t ^ m) = ∑' m : ℕ, b (m + n) * t ^ m :=
      mul_left_cancel₀ (pow_pos ht_pos (n + 1)).ne' hshift
    have ha_m_norm : Summable fun m : ℕ => ‖a (m + (n + 1)) * t ^ m‖ := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) ha_tail
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos ht_pos]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht_pos.le ht_le m) (abs_nonneg _)
    have hb_m_norm : Summable fun m : ℕ => ‖b (m + (n + 1)) * t ^ m‖ := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) hb_tail
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos ht_pos]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht_pos.le ht_le m) (abs_nonneg _)
    have ha_s1 : Summable fun m : ℕ => a (m + 1 + n) * t ^ (m + 1) := by
      refine (ha_m_norm.of_norm.mul_left t).congr fun m => ?_
      rw [show m + 1 + n = m + (n + 1) by omega, pow_succ]
      ring
    have hb_s1 : Summable fun m : ℕ => b (m + 1 + n) * t ^ (m + 1) := by
      refine (hb_m_norm.of_norm.mul_left t).congr fun m => ?_
      rw [show m + 1 + n = m + (n + 1) by omega, pow_succ]
      ring
    have h0a := tsum_eq_zero_add' (f := fun m : ℕ => a (m + n) * t ^ m) ha_s1
    have h0b := tsum_eq_zero_add' (f := fun m : ℕ => b (m + n) * t ^ m) hb_s1
    rw [h0a, h0b] at hcancel
    simp only [zero_add, pow_zero, mul_one] at hcancel
    have hta : (∑' m : ℕ, a (m + 1 + n) * t ^ (m + 1)) =
        t * ∑' m : ℕ, a (m + (n + 1)) * t ^ m := by
      rw [← tsum_mul_left]
      refine tsum_congr fun m => ?_
      rw [show m + 1 + n = m + (n + 1) by omega, pow_succ]
      ring
    have htb : (∑' m : ℕ, b (m + 1 + n) * t ^ (m + 1)) =
        t * ∑' m : ℕ, b (m + (n + 1)) * t ^ m := by
      rw [← tsum_mul_left]
      refine tsum_congr fun m => ?_
      rw [show m + 1 + n = m + (n + 1) by omega, pow_succ]
      ring
    rw [hta, htb] at hcancel
    have hba_eq : a n - b n =
        t * ((∑' m : ℕ, b (m + (n + 1)) * t ^ m) - ∑' m : ℕ, a (m + (n + 1)) * t ^ m) := by
      linarith
    have hba_norm : |∑' m : ℕ, a (m + (n + 1)) * t ^ m| ≤ Ca := by
      rw [← Real.norm_eq_abs]
      refine (norm_tsum_le_tsum_norm ha_m_norm).trans (ha_m_norm.tsum_le_tsum (fun m => ?_) ha_tail)
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos ht_pos]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht_pos.le ht_le m) (abs_nonneg _)
    have hbb_norm : |∑' m : ℕ, b (m + (n + 1)) * t ^ m| ≤ Cb := by
      rw [← Real.norm_eq_abs]
      refine (norm_tsum_le_tsum_norm hb_m_norm).trans (hb_m_norm.tsum_le_tsum (fun m => ?_) hb_tail)
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos ht_pos]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht_pos.le ht_le m) (abs_nonneg _)
    have hδ_le : δ ≤ t * (Ca + Cb) := by
      dsimp only [δ]
      rw [hba_eq, abs_mul, abs_of_pos ht_pos]
      refine mul_le_mul_of_nonneg_left ?_ ht_pos.le
      exact (abs_sub _ _).trans (by linarith)
    linarith

theorem summable_abs_quartetFreeMoment :
    ∃ t₀ : ℝ, 0 < t₀ ∧ Summable fun k : ℕ => |QuartetFreeMoments.quartetFreeMoment k| * t₀ ^ k := by
  let : CompleteSpace (M₆).dom := (M₆).closed.completeSpace_coe
  have hβ : 0 < β₆ := by norm_num [Quartet.qParamBeta, Quartet.qParamB]
  let r : ℝ := Quartet.semicircleCauchy β₆ (2 * β₆ + 1)
  have hr : 0 < r := Paley.FreeProb.semicircleCauchy_pos hβ (by linarith)
  have hs : Summable fun j => |avgCumulant β₆ (j + 1)| * r ^ j :=
    avgCumulant_radius hβ (by linarith)
  let m : ℝ := r / (‖(M₆).E‖ + 1)
  have hm : 0 < m := by dsimp only [m]; positivity
  have hEm : ‖(M₆).E‖ * m ≤ r := by
    dsimp only [m]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg (M₆).E]
  let C : ℝ :=
    (‖baseEmbed M₆‖ * (1 + ‖(1 : ContinuousMap Base ℝ)‖)) *
      (∑' j, |avgCumulant β₆ (j + 1)| * r ^ j)
  have hC : 0 ≤ C := mul_nonneg (by positivity) (tsum_nonneg fun _ => by positivity)
  let δ : ℝ := min (m / 2) (1 / 2 / (C + 1))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  let w : ℝ := ‖(M₆).A‖ + 1 + 1 / δ + 1
  have hwA1 : ‖(M₆).A‖ + 1 < w := by dsimp only [w]; linarith [one_div_pos.mpr hδ]
  have hwA : ‖(M₆).A‖ < w := by linarith
  have hw0 : 0 < w := (norm_nonneg (M₆).A).trans_lt hwA
  have hinv_le : (w - ‖(M₆).A‖)⁻¹ ≤ δ := by
    have hdiff : 1 / δ < w - ‖(M₆).A‖ := by dsimp only [w]; linarith
    have hdiff0 : 0 < w - ‖(M₆).A‖ := by linarith
    rw [inv_le_comm₀ hdiff0 hδ, ← one_div]
    exact hdiff.le
  have ha : Summable fun e : ℕ => w⁻¹ ^ (e + 1) * ‖QuartetFreeMoments.cornerPow M₆ e‖ := by
    refine (QuartetFreeMoments.summable_norm_cornerPow M₆ hwA).congr fun e => ?_
    rw [show ‖w⁻¹ ^ (e + 1) • QuartetFreeMoments.cornerPow M₆ e‖ =
        ‖w⁻¹ ^ (e + 1) • (QuartetFreeMoments.cornerPow M₆ e).val‖ from rfl,
      norm_smul, norm_pow, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw0)]
    rfl
  have hAt_le : (∑' e : ℕ, w⁻¹ ^ (e + 1) * ‖QuartetFreeMoments.cornerPow M₆ e‖) ≤ δ :=
    (QuartetFreeMoments.tsum_norm_cornerPow_le M₆ hwA).trans hinv_le
  have hAt_nn : 0 ≤ ∑' e : ℕ, w⁻¹ ^ (e + 1) * ‖QuartetFreeMoments.cornerPow M₆ e‖ :=
    tsum_nonneg fun _ => by positivity
  have hAt1 : (∑' e : ℕ, w⁻¹ ^ (e + 1) * ‖QuartetFreeMoments.cornerPow M₆ e‖) ≤ m / 2 :=
    hAt_le.trans (min_le_left _ _)
  have hAt2 : (∑' e : ℕ, w⁻¹ ^ (e + 1) * ‖QuartetFreeMoments.cornerPow M₆ e‖) * C ≤ 1 / 2 := by
    have hle1 := hAt_le.trans (min_le_right _ _)
    have hmul := mul_le_mul_of_nonneg_right hle1 (by linarith : 0 ≤ C + 1)
    rw [div_mul_cancel₀ _ (by linarith : C + 1 ≠ 0)] at hmul
    nlinarith
  have hA : (∑' e, w⁻¹ ^ (e + 1) * ‖QuartetFreeMoments.cornerPow M₆ e‖) +
      (∑' e, w⁻¹ ^ (e + 1) * ‖QuartetFreeMoments.cornerPow M₆ e‖) *
        (‖baseEmbed M₆‖ * (1 + ‖(1 : ContinuousMap Base ℝ)‖)) *
        (∑' j, |avgCumulant β₆ (j + 1)| * r ^ j) * m ≤ m := by
    have hrew : (∑' e, w⁻¹ ^ (e + 1) * ‖QuartetFreeMoments.cornerPow M₆ e‖) *
        (‖baseEmbed M₆‖ * (1 + ‖(1 : ContinuousMap Base ℝ)‖)) *
        (∑' j, |avgCumulant β₆ (j + 1)| * r ^ j) =
        (∑' e, w⁻¹ ^ (e + 1) * ‖QuartetFreeMoments.cornerPow M₆ e‖) * C := by
      dsimp only [C]; ring
    rw [hrew]
    nlinarith
  have hres := QuartetFreeMoments.hasSum_ncResolvent_pow (avgCumulant β₆) (baseEmbed M₆) (M₆).E
    (QuartetFreeMoments.cornerPow M₆) (inv_nonneg.mpr hw0.le) hm.le hs ha
    (QuartetFreeMoments.hasSum_cornerInverse_zero M₆ hwA1) hEm hA
  have hsum_q : Summable fun k : ℕ => QuartetFreeMoments.quartetFreeMoment k * w⁻¹ ^ (k + 1) := by
    have h1 := ((hres.map quartetSymTrace quartetSymTrace.continuous).mul_left 6).summable
    refine h1.congr fun k => ?_
    have hsmul (x : (M₆).dom) :
        quartetSymTrace (w⁻¹ ^ (k + 1) • x) = w⁻¹ ^ (k + 1) * quartetSymTrace x :=
      quartetSymTrace.map_smul (w⁻¹ ^ (k + 1)) x
    change 6 * quartetSymTrace (w⁻¹ ^ (k + 1) • QuartetFreeMoments.quartetMomentElem k) = _
    rw [hsmul, QuartetFreeMoments.quartetFreeMoment]
    ring
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hsum_q.tendsto_atTop_zero.eventually (Metric.ball_mem_nhds 0 one_pos))
  set B : ℝ := 1 + ∑ j ∈ Finset.range N, |QuartetFreeMoments.quartetFreeMoment j * w⁻¹ ^ (j + 1)|
  have hB_le : ∀ k : ℕ, |QuartetFreeMoments.quartetFreeMoment k * w⁻¹ ^ (k + 1)| ≤ B := by
    intro k
    by_cases hk : N ≤ k
    · have h1 := hN k hk
      rw [dist_zero_right, Real.norm_eq_abs] at h1
      have hnn : 0 ≤ ∑ j ∈ Finset.range N,
          |QuartetFreeMoments.quartetFreeMoment j * w⁻¹ ^ (j + 1)| :=
        Finset.sum_nonneg fun _ _ => abs_nonneg _
      dsimp only [B]
      linarith
    · have hlt : k < N := Nat.lt_of_not_ge hk
      have h1 := Finset.single_le_sum
        (f := fun j => |QuartetFreeMoments.quartetFreeMoment j * w⁻¹ ^ (j + 1)|)
        (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr hlt)
      dsimp only [B]
      linarith
  refine ⟨w⁻¹ / 2, by positivity, ?_⟩
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
    ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (B * w))
  have hrew : |QuartetFreeMoments.quartetFreeMoment k| * (w⁻¹ / 2) ^ k =
      |QuartetFreeMoments.quartetFreeMoment k * w⁻¹ ^ (k + 1)| * w * (1 / 2 : ℝ) ^ k := by
    rw [abs_mul, abs_pow, abs_of_pos (inv_pos.mpr hw0), pow_succ, div_eq_mul_inv, mul_pow,
      one_div]
    field_simp [hw0.ne']
  rw [hrew]
  have h1 := mul_le_mul_of_nonneg_right (hB_le k) hw0.le
  exact mul_le_mul_of_nonneg_right h1 (by positivity)

private lemma norm_inverse_one_sub_le_of_le_half {M : Type*} [NormedRing M] [CompleteSpace M]
    {x : M} (hx : ‖x‖ ≤ 1 / 2) :
    ‖Ring.inverse (1 - x)‖ ≤ 2 * (1 + ‖(1 : M)‖) := by
  have hx1 : ‖x‖ < 1 := lt_of_le_of_lt hx (by norm_num)
  rw [← geom_series_eq_inverse x hx1]
  have hgeom : Summable fun n : ℕ => (1 + ‖(1 : M)‖) * (1 / 2 : ℝ) ^ n :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 + ‖(1 : M)‖)
  have hbound : ∀ n : ℕ, ‖x ^ n‖ ≤ (1 + ‖(1 : M)‖) * (1 / 2 : ℝ) ^ n := fun n => by
    cases n with
    | zero =>
      rw [pow_zero, pow_zero, mul_one]
      linarith
    | succ n =>
      calc ‖x ^ (n + 1)‖
          ≤ ‖x‖ ^ (n + 1) := norm_pow_le' x (Nat.succ_pos n)
        _ ≤ (1 / 2 : ℝ) ^ (n + 1) := pow_le_pow_left₀ (norm_nonneg x) hx (n + 1)
        _ ≤ (1 + ‖(1 : M)‖) * (1 / 2 : ℝ) ^ (n + 1) :=
            le_mul_of_one_le_left (by positivity) (by linarith [norm_nonneg (1 : M)])
  have hsn : Summable fun n : ℕ => ‖x ^ n‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound hgeom
  calc ‖∑' n : ℕ, x ^ n‖
      ≤ ∑' n : ℕ, ‖x ^ n‖ := norm_tsum_le_tsum_norm hsn
    _ ≤ ∑' n : ℕ, (1 + ‖(1 : M)‖) * (1 / 2 : ℝ) ^ n := hsn.tsum_le_tsum hbound hgeom
    _ = (1 + ‖(1 : M)‖) * ∑' n : ℕ, (1 / 2 : ℝ) ^ n := tsum_mul_left
    _ = 2 * (1 + ‖(1 : M)‖) := by
        rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        ring

private lemma reduced_sum_corner {B R M : Type*} [NormedCommRing B] [NormedRing R] [NormedRing M]
    [NormedAlgebra ℝ B] [NormedAlgebra ℝ R] [NormedAlgebra ℝ M] [CompleteSpace M]
    (L : R →ₐ[ℝ] M) (C : M →L[ℝ] R) (E : R →L[ℝ] B) (S : Subalgebra ℝ M)
    (hfree : ∀ z, ReducedWord L C E S z → C z = 0)
    {U : M} {Z : R} (hu : U ∈ S) (hc : E (C U) = 0) (hz : E Z = 0)
    (hn : ‖U * L Z‖ < 1) : C (centeredResolvent U (L Z)) = 0 := by
  have h (n : ℕ) : ReducedWord L C E S ((U * L Z) ^ n * U) := by
    induction n with
    | zero => rw [pow_zero, one_mul]; exact .single hu hc
    | succ n ih => rw [pow_succ', mul_assoc]; exact .step hu hc hz ih
  have ht := ((summable_geometric_of_norm_lt_one hn).hasSum.mul_right U).map C C.continuous
  rw [geom_series_eq_inverse _ hn] at ht
  have hzero : HasSum (fun _ : ℕ => (0 : R)) (C (centeredResolvent U (L Z))) :=
    ht.congr_fun fun n => (hfree _ (h n)).symm
  exact hzero.unique hasSum_zero

def cornerPowAmb {M : Type*} [Ring M] (P T : M) : ℕ → M
  | 0 => P
  | k + 1 => cornerPowAmb P T k * T

theorem cornerPowAmb_eq_pow {M : Type*} [Ring M] {P T : M} (hPT : P * T = T) :
    ∀ k : ℕ, 1 ≤ k → cornerPowAmb P T k = T ^ k
  | 0, h => by omega
  | 1, _ => by simp [cornerPowAmb, hPT]
  | k + 2, _ => by
    rw [cornerPowAmb, cornerPowAmb_eq_pow hPT (k + 1) (Nat.succ_pos k), ← pow_succ]

private lemma cornerPowAmb_left_P {M : Type*} [Ring M] {P T : M} (hP : P * P = P) :
    ∀ k : ℕ, P * cornerPowAmb P T k = cornerPowAmb P T k
  | 0 => hP
  | k + 1 => by rw [cornerPowAmb, ← mul_assoc, cornerPowAmb_left_P hP k]

private lemma cornerPowAmb_right_P {M : Type*} [Ring M] {P T : M}
    (hP : P * P = P) (hTP : T * P = T) :
    ∀ k : ℕ, cornerPowAmb P T k * P = cornerPowAmb P T k
  | 0 => hP
  | k + 1 => by rw [cornerPowAmb, mul_assoc, hTP]

private lemma cornerPowAmb_mul_left_T {M : Type*} [Ring M] {P T : M}
    (hPT : P * T = T) (hTP : T * P = T) :
    ∀ k : ℕ, T * cornerPowAmb P T k = cornerPowAmb P T (k + 1)
  | 0 => by simp only [cornerPowAmb, hTP, hPT]
  | k + 1 => by
    rw [cornerPowAmb, ← mul_assoc, cornerPowAmb_mul_left_T hPT hTP k]
    rfl

theorem norm_cornerPowAmb_le {M : Type*} [NormedRing M] (P T : M) :
    ∀ k : ℕ, ‖cornerPowAmb P T k‖ ≤ ‖P‖ * ‖T‖ ^ k
  | 0 => by simp [cornerPowAmb]
  | k + 1 => by
    rw [cornerPowAmb, pow_succ, ← mul_assoc]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_cornerPowAmb_le P T k)
      (norm_nonneg T))

theorem hasSum_cornerInverse_amb {M : Type*} [NormedRing M] [NormedAlgebra ℝ M]
    [CompleteSpace M] {P T : M} (hP : P * P = P) (hPT : P * T = T) (hTP : T * P = T)
    {w : ℝ} (hw : ‖T‖ < w) :
    let S := w • P - T + (1 - P)
    IsUnit S ∧ HasSum (fun k : ℕ => w⁻¹ ^ (k + 1) • cornerPowAmb P T k)
      (P * Ring.inverse S * P) := by
  have hw0 : 0 < w := (norm_nonneg T).trans_lt hw
  have hq : ‖T‖ * w⁻¹ < 1 := by
    rw [← div_eq_mul_inv, div_lt_one hw0]
    exact hw
  have hsn : Summable fun k : ℕ => ‖w⁻¹ ^ (k + 1) • cornerPowAmb P T k‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
      ((summable_geometric_of_lt_one (by positivity) hq).mul_left (w⁻¹ * ‖P‖))
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hw0.le) _),
      pow_succ', mul_pow]
    calc w⁻¹ * w⁻¹ ^ k * ‖cornerPowAmb P T k‖
        ≤ w⁻¹ * w⁻¹ ^ k * (‖P‖ * ‖T‖ ^ k) :=
          mul_le_mul_of_nonneg_left (norm_cornerPowAmb_le P T k) (by positivity)
      _ = w⁻¹ * ‖P‖ * (‖T‖ ^ k * w⁻¹ ^ k) := by ring
  obtain ⟨Rsum, hR⟩ := hsn.of_norm
  have hPR : P * Rsum = Rsum :=
    ((hR.mul_left P).congr_fun fun k => by rw [mul_smul_comm, cornerPowAmb_left_P hP]).unique hR
  have hRP : Rsum * P = Rsum :=
    ((hR.mul_right P).congr_fun fun k => by rw [smul_mul_assoc, cornerPowAmb_right_P hP hTP]).unique
      hR
  have hTR : HasSum (fun k : ℕ => w⁻¹ ^ (k + 1) • cornerPowAmb P T (k + 1)) (T * Rsum) :=
    (hR.mul_left T).congr_fun fun k => by rw [mul_smul_comm, cornerPowAmb_mul_left_T hPT hTP]
  have hRT : HasSum (fun k : ℕ => w⁻¹ ^ (k + 1) • cornerPowAmb P T (k + 1)) (Rsum * T) :=
    (hR.mul_right T).congr_fun fun k => by rw [smul_mul_assoc, cornerPowAmb]
  have hwR : HasSum (fun k : ℕ => w⁻¹ ^ k • cornerPowAmb P T k) (w • Rsum) :=
    (hR.const_smul w).congr_fun fun k => by
      rw [smul_smul, pow_succ', ← mul_assoc, mul_inv_cancel₀ hw0.ne', one_mul]
  have hshiftL := (hasSum_nat_add_iff (f := fun k : ℕ => w⁻¹ ^ k • cornerPowAmb P T k) 1).mp hTR
  have hshiftR := (hasSum_nat_add_iff (f := fun k : ℕ => w⁻¹ ^ k • cornerPowAmb P T k) 1).mp hRT
  rw [Finset.sum_range_one, pow_zero, one_smul, cornerPowAmb] at hshiftL hshiftR
  have hL : (w • P - T) * Rsum = P := by
    have := hwR.unique hshiftL
    rw [sub_mul, smul_mul_assoc, hPR, this, add_sub_cancel_left]
  have hR_eq : Rsum * (w • P - T) = P := by
    have := hwR.unique hshiftR
    rw [mul_sub, mul_smul_comm, hRP, this, add_sub_cancel_left]
  let S : M := w • P - T + (1 - P)
  let Q : M := Rsum + (1 - P)
  have hSQ : S * Q = 1 := by
    dsimp only [S, Q]
    rw [add_mul, mul_add, mul_add, hL,
      show (1 - P) * Rsum = 0 by rw [sub_mul, one_mul, hPR, sub_self],
      show (w • P - T) * (1 - P) = 0 by
        rw [mul_sub, mul_one, sub_mul, smul_mul_assoc, hP, hTP, sub_self],
      show (1 - P) * (1 - P) = 1 - P by rw [mul_sub, mul_one, sub_mul, one_mul, hP]; abel]
    abel
  have hQS : Q * S = 1 := by
    dsimp only [S, Q]
    rw [add_mul, mul_add, mul_add, hR_eq,
      show Rsum * (1 - P) = 0 by rw [mul_sub, mul_one, hRP, sub_self],
      show (1 - P) * (w • P - T) = 0 by
        rw [sub_mul, one_mul, mul_sub, mul_smul_comm, hP, hPT, sub_self],
      show (1 - P) * (1 - P) = 1 - P by rw [mul_sub, mul_one, sub_mul, one_mul, hP]; abel]
    abel
  have hu : IsUnit S := isUnit_iff_exists.mpr ⟨Q, hSQ, hQS⟩
  have hinv : Ring.inverse S = Q := by
    have := congrArg (Ring.inverse S * ·) hSQ
    rw [← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul, mul_one] at this
    exact this.symm
  have hcomp : P * Ring.inverse S * P = Rsum := by
    rw [hinv]
    dsimp only [Q]
    rw [mul_add, add_mul, hPR, hRP,
      show P * (1 - P) = 0 by rw [mul_sub, mul_one, hP, sub_self], zero_mul, add_zero]
  refine ⟨hu, ?_⟩
  rw [hcomp]
  exact hR

private lemma corner_resolvent_factor_C_eq
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (M0 : SubordinationModel H) {β : ℝ}
    {M : Type*} [NormedRing M] [NormedAlgebra ℝ M] [CompleteSpace M]
    (L : M0.dom →ₐ[ℝ] M) (C : M →L[ℝ] M0.dom) (S : Subalgebra ℝ M)
    (Y : M) (hY : Y ∈ S) (hS : IsClosed (S : Set M))
    (hbase : ∀ b, L (baseEmbed M0 b) ∈ S)
    (hfix : ∀ a, C (L a) = a)
    (hbimod : ∀ a z b, C (L a * z * L b) = a * C z * b)
    (hfree : ∀ z, ReducedWord L C M0.E S z → C z = 0)
    {w : ℝ} {K : M0.dom}
    (hPK : M0.projection * K = K)
    (hWK : (w • M0.projection - ⟨M0.A, M0.memA⟩) * K =
      M0.projection + M0.projection *
        baseEmbed M0 (baseRTransform (avgCumulant β) (M0.E K)) * K)
    (hSM_unit : IsUnit (w • L M0.projection -
      (L ⟨M0.A, M0.memA⟩ + L M0.projection * Y * L M0.projection) +
      (1 - L M0.projection)))
    (hXG_lt : ‖(Y - L (baseEmbed M0 (baseRTransform (avgCumulant β) (M0.E K)))) *
      L (baseEmbed M0 (M0.E K))‖ < 1)
    (hUZ_lt : ‖centeredResolvent
      (Y - L (baseEmbed M0 (baseRTransform (avgCumulant β) (M0.E K))))
      (L (baseEmbed M0 (M0.E K))) * L (K - baseEmbed M0 (M0.E K))‖ < 1)
    (hcU : M0.E (C (centeredResolvent
      (Y - L (baseEmbed M0 (baseRTransform (avgCumulant β) (M0.E K))))
      (L (baseEmbed M0 (M0.E K))))) = 0) :
    let PM : M := L M0.projection
    let T : M := L ⟨M0.A, M0.memA⟩ + PM * Y * PM
    C (PM * Ring.inverse (w • PM - T + (1 - PM)) * PM) = K := by
  let P0 : M0.dom := M0.projection
  let A0 : M0.dom := ⟨M0.A, M0.memA⟩
  let PM : M := L P0
  let T : M := L A0 + PM * Y * PM
  set g : ContinuousMap Base ℝ := M0.E K
  set a : M0.dom := baseEmbed M0 (baseRTransform (avgCumulant β) g)
  set X : M := Y - L a
  set G : M := L (baseEmbed M0 g)
  set U : M := centeredResolvent X G
  set V : M := centeredResolvent U (L (K - baseEmbed M0 g))
  have hU_mem : U ∈ S := by
    have hX_mem : X ∈ S := S.sub_mem hY (hbase _)
    have hG_mem : G ∈ S := hbase _
    change Ring.inverse (1 - X * G) * X ∈ S
    rw [← geom_series_eq_inverse _ hXG_lt]
    exact S.mul_mem (tsum_mem hS fun i => S.pow_mem (S.mul_mem hX_mem hG_mem) i) hX_mem
  have hEZ : M0.E (K - baseEmbed M0 g) = 0 := by
    rw [map_sub, baseEmbed_retract, sub_self]
  have hCV : C V = 0 := reduced_sum_corner L C M0.E S hfree hU_mem hcU hEZ hUZ_lt
  have hP_LK : PM * L K = L K := by dsimp only [PM]; rw [← map_mul, hPK]
  have hSM_LK : (w • PM - T + (1 - PM)) * L K = PM - PM * X * L K := by
    have h1 : (w • PM - L A0) * L K = PM + PM * L a * L K := by
      have := congrArg L hWK
      simpa only [map_sub, map_smul, map_add, map_mul] using this
    have h3 : (1 - PM) * L K = 0 := by rw [sub_mul, one_mul, hP_LK, sub_self]
    have h4 : (PM * Y * PM) * L K = PM * Y * L K := by rw [mul_assoc (PM * Y), hP_LK]
    dsimp only [T, X]
    rw [add_mul, h3, add_zero, ← sub_sub, sub_mul, h1, h4, mul_sub, sub_mul]
    abel
  have hU_id : (1 - X * G) * U = X := by
    have ha : IsUnit (1 - X * G) := (Units.oneSub _ hXG_lt).isUnit
    dsimp only [U, centeredResolvent]
    rw [← mul_assoc, Ring.mul_inverse_cancel _ ha, one_mul]
  have hV_id : (1 - U * (L K - G)) * V = U := by
    have hsub : L (K - baseEmbed M0 g) = L K - G := map_sub L K (baseEmbed M0 g)
    have hlt : ‖U * (L K - G)‖ < 1 := by rwa [← hsub]
    have hb : IsUnit (1 - U * (L K - G)) := (Units.oneSub _ hlt).isUnit
    dsimp only [V, centeredResolvent]
    rw [hsub, ← mul_assoc, Ring.mul_inverse_cancel _ hb, one_mul]
  have hfac : (1 - X * G) * (1 - U * (L K - G)) = 1 - X * L K := by
    rw [mul_sub, mul_one, ← mul_assoc, hU_id, mul_sub]
    abel
  have hSM_prod : (w • PM - T + (1 - PM)) * (L K + L K * V * L K) = PM := by
    rw [mul_add, ← mul_assoc, ← mul_assoc, hSM_LK]
    have hstep : (PM - PM * X * L K) * V = PM * X := by
      have hrew : PM - PM * X * L K = PM * ((1 - X * G) * (1 - U * (L K - G))) := by
        rw [hfac, mul_sub PM 1 (X * L K), mul_one, mul_assoc PM X (L K)]
      rw [hrew, mul_assoc PM, mul_assoc (1 - X * G), hV_id, hU_id]
    rw [hstep]
    abel
  have hcomp_eq : PM * Ring.inverse (w • PM - T + (1 - PM)) * PM = L K + L K * V * L K := by
    have h1 := congrArg (Ring.inverse (w • PM - T + (1 - PM)) * ·) hSM_prod
    rw [← mul_assoc, Ring.inverse_mul_cancel _ hSM_unit, one_mul] at h1
    have h2 := congrArg (PM * ·) h1
    rw [mul_add, ← mul_assoc, ← mul_assoc, hP_LK, ← mul_assoc PM (Ring.inverse _)] at h2
    exact h2.symm
  change C (PM * Ring.inverse (w • PM - T + (1 - PM)) * PM) = K
  rw [hcomp_eq, map_add, hfix, hbimod, hCV, mul_zero, zero_mul, add_zero]

theorem amalgModel_cornerResolvent_eventually_eq
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (M0 : SubordinationModel H) {β : ℝ} (hβ : 0 < β)
    {M : Type*} [NormedRing M] [NormedAlgebra ℝ M] [CompleteSpace M]
    (L : M0.dom →ₐ[ℝ] M) (hL : Continuous L)
    (C : M →L[ℝ] M0.dom) (S : Subalgebra ℝ M)
    (Y : M) (hY : Y ∈ S) (hS : IsClosed (S : Set M))
    (hbase : ∀ b, L (baseEmbed M0 b) ∈ S)
    (hfix : ∀ a, C (L a) = a)
    (hbimod : ∀ a z b, C (L a * z * L b) = a * C z * b)
    (hfree : ∀ z, ReducedWord L C M0.E S z → C z = 0)
    (hcenter : ∀ g : ContinuousMap Base ℝ,
      ‖g‖ < Quartet.semicircleCauchy β (2 * β + 1) →
      M0.E (C (centeredResolvent
        (Y - L (baseEmbed M0 (baseRTransform (avgCumulant β) g)))
        (L (baseEmbed M0 g)))) = 0) :
    let PM : M := L M0.projection
    let T : M := L ⟨M0.A, M0.memA⟩ + PM * Y * PM
    ∀ᶠ w : ℝ in atTop,
      C (PM * Ring.inverse (w • PM - T + (1 - PM)) * PM) =
        ncResolvent (avgCumulant β) (baseEmbed M0) M0.E (M0.cornerInverse w 0) := by
  let : CompleteSpace M0.dom := M0.closed.completeSpace_coe
  let P0 : M0.dom := M0.projection
  let A0 : M0.dom := ⟨M0.A, M0.memA⟩
  let PM : M := L P0
  let T : M := L A0 + PM * Y * PM
  have hP0_sq : P0 * P0 = P0 := Subtype.ext M0.proj
  have hPM_sq : PM * PM = PM := by
    dsimp only [PM]
    rw [← map_mul, hP0_sq]
  have hPM_T : PM * T = T := by
    dsimp only [T, PM]
    rw [mul_add, ← map_mul, show P0 * A0 = A0 from Subtype.ext M0.leftA,
      ← mul_assoc, ← mul_assoc, hPM_sq]
  have hT_PM : T * PM = T := by
    dsimp only [T, PM]
    rw [add_mul, ← map_mul, show A0 * P0 = A0 from Subtype.ext M0.rightA,
      mul_assoc (PM * Y), hPM_sq]
  let r : ℝ := Quartet.semicircleCauchy β (2 * β + 1)
  have hr : 0 < r := Paley.FreeProb.semicircleCauchy_pos hβ (by linarith)
  have hs : Summable fun i => |avgCumulant β (i + 1)| * r ^ i :=
    avgCumulant_radius hβ (by linarith)
  let Lclm : M0.dom →L[ℝ] M := ⟨L.toLinearMap, hL⟩
  let Rmax : ℝ := (1 + ‖(1 : ContinuousMap Base ℝ)‖) * rMajorant (avgCumulant β) r
  let CX : ℝ := ‖Y‖ + ‖Lclm‖ * ‖baseEmbed M0‖ * Rmax
  let CG : ℝ := ‖Lclm‖ * ‖baseEmbed M0‖ * ‖M0.E‖
  let CU : ℝ := 2 * (1 + ‖(1 : M)‖) * CX
  let CZ : ℝ := ‖Lclm‖ * (1 + ‖baseEmbed M0‖ * ‖M0.E‖)
  let ε : ℝ := min (1 / (2 * (CX * CG + 1))) (1 / (CU * CZ + 1))
  have hRmax_nn : 0 ≤ Rmax := by
    dsimp only [Rmax, rMajorant]
    exact mul_nonneg (by positivity) (tsum_nonneg fun _ => by positivity)
  have hCX_nn : 0 ≤ CX := by dsimp only [CX]; positivity
  have hCG_nn : 0 ≤ CG := by dsimp only [CG]; positivity
  have hCU_nn : 0 ≤ CU := by dsimp only [CU]; positivity
  have hCZ_nn : 0 ≤ CZ := by dsimp only [CZ]; positivity
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  obtain ⟨m0, δ0, hδ0, hsmall0⟩ := exists_smallResolvent (avgCumulant β) (baseEmbed M0) M0.E hr
  let m : ℝ := min m0 (ε / 2)
  let δ : ℝ := min δ0 (m / 2)
  have hm_pos : 0 < m := lt_min (hsmall0 0 (by simpa using hδ0)).1 (by positivity)
  have hδ_pos : 0 < δ := lt_min hδ0 (by positivity)
  filter_upwards [eventually_gt_atTop (max (‖T‖ + 1) (‖M0.A‖ + 1 + 1 / δ))] with w hw
  have hwT : ‖T‖ < w := by
    have := lt_of_le_of_lt (le_max_left _ _) hw
    linarith
  have hwA1 : ‖M0.A‖ + 1 < w := by
    have := lt_of_le_of_lt (le_max_right _ _) hw
    linarith [one_div_pos.mpr hδ_pos]
  obtain ⟨hSM_unit, _⟩ := hasSum_cornerInverse_amb hPM_sq hPM_T hT_PM hwT
  set D : M0.dom := M0.cornerInverse w 0
  have hD_lt : ‖D‖ < δ := by
    have h1 := M0.norm_cornerInverse_zero hwA1
    have h2 : 1 / δ < w - ‖M0.A‖ := by
      have := lt_of_le_of_lt (le_max_right _ _) hw
      linarith
    have h3 : (w - ‖M0.A‖)⁻¹ < δ := by
      rw [inv_lt_comm₀ (by linarith) hδ_pos, ← one_div]
      exact h2
    exact h1.trans_lt h3
  have hsmall : SmallResolvent (avgCumulant β) (baseEmbed M0) M0.E D r m := by
    have hs0 := hsmall0 D (hD_lt.trans_le (min_le_left _ _))
    refine ⟨hm_pos, lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (norm_nonneg M0.E)) hs0.2.1,
      (hD_lt.le.trans (min_le_right _ _)), hs0.2.2.2⟩
  set K : M0.dom := ncResolvent (avgCumulant β) (baseEmbed M0) M0.E D
  set g : ContinuousMap Base ℝ := M0.E K
  set a : M0.dom := baseEmbed M0 (baseRTransform (avgCumulant β) g)
  obtain ⟨hg, _, _, hK_eq⟩ := subordination_series_eq hr hs hsmall
  obtain ⟨hnc_s, hnc_le⟩ := ncWordVal_summable hr hs hsmall
  have hK_norm : ‖K‖ < ε :=
    (norm_tsum_le_tsum_norm hnc_s).trans_lt
      (hnc_le.trans_lt (lt_of_le_of_lt (min_le_right _ _) (by linarith)))
  have hPK : P0 * K = K := by
    calc P0 * K = P0 * (D + D * a * K) := congrArg (P0 * ·) hK_eq
      _ = P0 * D + (P0 * D) * a * K := by rw [mul_add, ← mul_assoc, ← mul_assoc]
      _ = D + D * a * K := by rw [M0.projection_cornerInverse w 0]
      _ = K := hK_eq.symm
  have hWK : (w • P0 - A0) * K = P0 + P0 * a * K := by
    calc (w • P0 - A0) * K = (w • P0 - A0) * (D + D * a * K) := congrArg _ hK_eq
      _ = (w • P0 - A0) * D + ((w • P0 - A0) * D) * a * K := by
          rw [mul_add, ← mul_assoc, ← mul_assoc]
      _ = P0 + P0 * a * K := by rw [M0.mul_cornerInverse_zero hwA1]
  set X : M := Y - L a
  set G : M := L (baseEmbed M0 g)
  set U : M := centeredResolvent X G
  have hX_le : ‖X‖ ≤ CX := by
    have hRa := (baseRTransform_bound hr hs hg.le).2
    have hLa : ‖L a‖ ≤ ‖Lclm‖ * ‖baseEmbed M0‖ * Rmax := by
      calc ‖L a‖ = ‖Lclm a‖ := rfl
        _ ≤ ‖Lclm‖ * ‖a‖ := Lclm.le_opNorm a
        _ ≤ ‖Lclm‖ * (‖baseEmbed M0‖ * ‖baseRTransform (avgCumulant β) g‖) :=
            mul_le_mul_of_nonneg_left ((baseEmbed M0).le_opNorm _) (norm_nonneg Lclm)
        _ ≤ ‖Lclm‖ * (‖baseEmbed M0‖ * Rmax) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hRa (norm_nonneg (baseEmbed M0))) (norm_nonneg Lclm)
        _ = ‖Lclm‖ * ‖baseEmbed M0‖ * Rmax := by ring
    exact (norm_sub_le Y (L a)).trans (add_le_add le_rfl hLa)
  have hG_le : ‖G‖ ≤ CG * ‖K‖ := by
    calc ‖G‖ = ‖Lclm (baseEmbed M0 g)‖ := rfl
      _ ≤ ‖Lclm‖ * ‖baseEmbed M0 g‖ := Lclm.le_opNorm _
      _ ≤ ‖Lclm‖ * (‖baseEmbed M0‖ * ‖g‖) :=
          mul_le_mul_of_nonneg_left ((baseEmbed M0).le_opNorm _) (norm_nonneg Lclm)
      _ ≤ ‖Lclm‖ * (‖baseEmbed M0‖ * (‖M0.E‖ * ‖K‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (M0.E.le_opNorm K) (norm_nonneg (baseEmbed M0)))
            (norm_nonneg Lclm)
      _ = CG * ‖K‖ := by dsimp only [CG]; ring
  have hXG_half : ‖X * G‖ ≤ 1 / 2 := by
    have h1 : ‖K‖ ≤ 1 / (2 * (CX * CG + 1)) := hK_norm.le.trans (min_le_left _ _)
    calc ‖X * G‖ ≤ ‖X‖ * ‖G‖ := norm_mul_le X G
      _ ≤ CX * (CG * ‖K‖) := mul_le_mul hX_le hG_le (norm_nonneg G) hCX_nn
      _ = (CX * CG) * ‖K‖ := by ring
      _ ≤ (CX * CG + 1) * (1 / (2 * (CX * CG + 1))) :=
          mul_le_mul (by linarith) h1 (norm_nonneg K) (by positivity)
      _ = 1 / 2 := by field_simp [show CX * CG + 1 ≠ 0 by positivity]
  have hXG_lt : ‖X * G‖ < 1 := lt_of_le_of_lt hXG_half (by norm_num)
  have hU_le : ‖U‖ ≤ CU := by
    calc ‖U‖ = ‖Ring.inverse (1 - X * G) * X‖ := rfl
      _ ≤ ‖Ring.inverse (1 - X * G)‖ * ‖X‖ := norm_mul_le _ _
      _ ≤ (2 * (1 + ‖(1 : M)‖)) * CX :=
          mul_le_mul (norm_inverse_one_sub_le_of_le_half hXG_half) hX_le
            (norm_nonneg X) (by positivity)
  have hZ_le : ‖L (K - baseEmbed M0 g)‖ ≤ CZ * ‖K‖ := by
    calc ‖L (K - baseEmbed M0 g)‖ = ‖Lclm (K - baseEmbed M0 g)‖ := rfl
      _ ≤ ‖Lclm‖ * ‖K - baseEmbed M0 g‖ := Lclm.le_opNorm _
      _ ≤ ‖Lclm‖ * (‖K‖ + ‖baseEmbed M0 g‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg Lclm)
      _ ≤ ‖Lclm‖ * (‖K‖ + ‖baseEmbed M0‖ * (‖M0.E‖ * ‖K‖)) := by
          refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (norm_nonneg Lclm)
          exact ((baseEmbed M0).le_opNorm g).trans
            (mul_le_mul_of_nonneg_left (M0.E.le_opNorm K) (norm_nonneg (baseEmbed M0)))
      _ = CZ * ‖K‖ := by dsimp only [CZ]; ring
  have hUZ_lt : ‖U * L (K - baseEmbed M0 g)‖ < 1 := by
    have h1 : ‖K‖ < 1 / (CU * CZ + 1) := lt_of_lt_of_le hK_norm (min_le_right _ _)
    calc ‖U * L (K - baseEmbed M0 g)‖
        ≤ ‖U‖ * ‖L (K - baseEmbed M0 g)‖ := norm_mul_le _ _
      _ ≤ CU * (CZ * ‖K‖) := mul_le_mul hU_le hZ_le (norm_nonneg _) hCU_nn
      _ = (CU * CZ) * ‖K‖ := by ring
      _ ≤ (CU * CZ + 1) * ‖K‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg K)
      _ < (CU * CZ + 1) * (1 / (CU * CZ + 1)) :=
          mul_lt_mul_of_pos_left h1 (by positivity)
      _ = 1 := by field_simp [show CU * CZ + 1 ≠ 0 by positivity]
  exact corner_resolvent_factor_C_eq M0 L C S Y hY hS hbase hfix hbimod hfree hPK hWK hSM_unit
    hXG_lt hUZ_lt (hcenter g hg)

/-- Exact amalgamated free product moment identity: in any Banach-algebra amalgamated free
product model of `quartetConcreteModel` (`M₆`) with a free Mellin variable `Y` matching the
`avgCumulant β₆` R-transform (`hcenter`), the compressed power traces of
`L ⟨quartetA, quartetA_mem⟩ + L P * Y * L P` coincide identically with
`QuartetFreeMoments.quartetFreeMoment j` for all `j ≥ 1`. -/
theorem quartetFreeMoment_eq_amalgModel_trace
    {M : Type*} [NormedRing M] [NormedAlgebra ℝ M] [CompleteSpace M]
    (L : (M₆).dom →ₐ[ℝ] M) (hL : Continuous L)
    (C : M →L[ℝ] (M₆).dom) (S : Subalgebra ℝ M)
    (Y : M) (hY : Y ∈ S) (hS : IsClosed (S : Set M))
    (hbase : ∀ b, L (baseEmbed M₆ b) ∈ S)
    (hfix : ∀ a, C (L a) = a)
    (hbimod : ∀ a z b, C (L a * z * L b) = a * C z * b)
    (hfree : ∀ z, ReducedWord L C (M₆).E S z → C z = 0)
    (hcenter : ∀ g : ContinuousMap Base ℝ,
      ‖g‖ < Quartet.semicircleCauchy β₆ (2 * β₆ + 1) →
      (M₆).E (C (centeredResolvent
        (Y - L (baseEmbed M₆ (baseRTransform (avgCumulant β₆) g)))
        (L (baseEmbed M₆ g)))) = 0)
    (j : ℕ) (hj : 1 ≤ j) :
    6 * quartetSymTrace (C ((L ⟨quartetA, quartetA_mem⟩ +
        L (M₆).projection * Y * L (M₆).projection) ^ j)) =
      QuartetFreeMoments.quartetFreeMoment j := by
  let P0 : (M₆).dom := (M₆).projection
  let A0 : (M₆).dom := ⟨quartetA, quartetA_mem⟩
  let PM : M := L P0
  let T : M := L A0 + PM * Y * PM
  have hP0_sq : P0 * P0 = P0 := Subtype.ext (M₆).proj
  have hPM_sq : PM * PM = PM := by
    dsimp only [PM]
    rw [← map_mul, hP0_sq]
  have hPM_T : PM * T = T := by
    dsimp only [T, PM]
    rw [mul_add, ← map_mul, show P0 * A0 = A0 from Subtype.ext (M₆).leftA,
      ← mul_assoc, ← mul_assoc, hPM_sq]
  have hT_PM : T * PM = T := by
    dsimp only [T, PM]
    rw [add_mul, ← map_mul, show A0 * P0 = A0 from Subtype.ext (M₆).rightA,
      mul_assoc (PM * Y), hPM_sq]
  have hβ : 0 < β₆ := by norm_num [Quartet.qParamBeta, Quartet.qParamB]
  let φ : M →L[ℝ] ℝ := quartetSymTrace.comp C
  have hres_ev := amalgModel_cornerResolvent_eventually_eq M₆ hβ L hL C S Y hY hS hbase hfix hbimod
    hfree hcenter
  have hev_eq : ∀ᶠ w : ℝ in atTop,
      (∑' k : ℕ, (6 * quartetSymTrace (C (cornerPowAmb PM T k))) * w⁻¹ ^ (k + 1)) =
        ∑' k : ℕ, QuartetFreeMoments.quartetFreeMoment k * w⁻¹ ^ (k + 1) := by
    filter_upwards [QuartetFreeMoments.quartetSymTrace_ncResolvent_eq_tsum_pow,
      hres_ev, eventually_gt_atTop (‖T‖ + 1)] with w hq_eq hC_eq hw
    have hwT : ‖T‖ < w := by linarith
    obtain ⟨_, hHasSum⟩ := hasSum_cornerInverse_amb hPM_sq hPM_T hT_PM hwT
    have htr_has := (hHasSum.map φ φ.continuous).mul_left 6
    have htr_lhs : (∑' k : ℕ, (6 * quartetSymTrace (C (cornerPowAmb PM T k))) * w⁻¹ ^ (k + 1)) =
        6 * quartetSymTrace (C (PM * Ring.inverse (w • PM - T + (1 - PM)) * PM)) := by
      refine (htr_has.congr_fun fun k => ?_).tsum_eq
      change 6 * φ (cornerPowAmb PM T k) * w⁻¹ ^ (k + 1) =
        6 * φ (w⁻¹ ^ (k + 1) • cornerPowAmb PM T k)
      rw [φ.map_smul, smul_eq_mul]
      ring
    rw [htr_lhs]
    exact (congrArg (fun x : (M₆).dom => 6 * quartetSymTrace x) hC_eq).trans hq_eq
  obtain ⟨t₂, ht₂, hb_sum⟩ := summable_abs_quartetFreeMoment
  let t₁ : ℝ := (2 * (‖T‖ + 1))⁻¹
  have ht₁ : 0 < t₁ := by dsimp only [t₁]; positivity
  let t₀ : ℝ := min t₁ t₂
  have ht₀ : 0 < t₀ := lt_min ht₁ ht₂
  have ha_sum : Summable fun k : ℕ =>
      |6 * quartetSymTrace (C (cornerPowAmb PM T k))| * t₀ ^ k := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
      ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (6 * ‖φ‖ * ‖PM‖))
    have h1 : |6 * quartetSymTrace (C (cornerPowAmb PM T k))| ≤
        6 * ‖φ‖ * (‖PM‖ * ‖T‖ ^ k) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      calc |quartetSymTrace (C (cornerPowAmb PM T k))|
          = ‖φ (cornerPowAmb PM T k)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖φ‖ * ‖cornerPowAmb PM T k‖ := φ.le_opNorm _
        _ ≤ ‖φ‖ * (‖PM‖ * ‖T‖ ^ k) :=
            mul_le_mul_of_nonneg_left (norm_cornerPowAmb_le PM T k) (norm_nonneg φ)
    have hT_t0 : ‖T‖ * t₀ ≤ 1 / 2 := by
      calc ‖T‖ * t₀ ≤ ‖T‖ * t₁ := mul_le_mul_of_nonneg_left (min_le_left _ _) (norm_nonneg _)
        _ ≤ (‖T‖ + 1) * (2 * (‖T‖ + 1))⁻¹ :=
            mul_le_mul_of_nonneg_right (by linarith) ht₁.le
        _ = 1 / 2 := by field_simp [show ‖T‖ + 1 ≠ 0 by positivity]
    calc |6 * quartetSymTrace (C (cornerPowAmb PM T k))| * t₀ ^ k
        ≤ 6 * ‖φ‖ * (‖PM‖ * ‖T‖ ^ k) * t₀ ^ k :=
          mul_le_mul_of_nonneg_right h1 (pow_nonneg ht₀.le k)
      _ = 6 * ‖φ‖ * ‖PM‖ * (‖T‖ * t₀) ^ k := by rw [mul_pow]; ring
      _ ≤ 6 * ‖φ‖ * ‖PM‖ * (1 / 2 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) hT_t0 k) (by positivity)
  have hb_sum' : Summable fun k : ℕ => |QuartetFreeMoments.quartetFreeMoment k| * t₀ ^ k :=
    Summable.of_nonneg_of_le (fun _ => by positivity) (fun k =>
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht₀.le (min_le_right _ _) k) (abs_nonneg _))
      hb_sum
  have hall := eq_of_tsum_inv_pow_eventually_eq ht₀ ha_sum hb_sum' hev_eq
  have hj_eq := hall j
  rwa [cornerPowAmb_eq_pow hPM_T j hj] at hj_eq

/-- Symbolic raw word corresponding to a binary word `w : Fin j → Bool` in the quartet
generators `gDet` (`false`) and `gMel` (`true`). -/
def quartetRawWord {S : SymbolicAmalgSystem} (gDet : S.Gen .det) (gMel : S.Gen .mel)
    {j : ℕ} (w : Fin j → Bool) : List (Sigma S.Gen) :=
  (List.ofFn w).map fun c => if c then ⟨.mel, gMel⟩ else ⟨.det, gDet⟩

theorem quartetRawWord_length {S : SymbolicAmalgSystem} (gDet : S.Gen .det) (gMel : S.Gen .mel)
    {j : ℕ} (w : Fin j → Bool) :
    (quartetRawWord gDet gMel w).length = j := by
  simp [quartetRawWord]

theorem quartetRawWord_totalDeg_le {S : SymbolicAmalgSystem} (gDet : S.Gen .det) (gMel : S.Gen .mel)
    {j : ℕ} (w : Fin j → Bool) :
    totalDeg S (quartetRawWord gDet gMel w) ≤
      j * max (S.degG .det gDet) (S.degG .mel gMel) := by
  have haux : ∀ l : List Bool,
      totalDeg S (l.map fun c => if c then ⟨.mel, gMel⟩ else ⟨.det, gDet⟩) ≤
        l.length * max (S.degG .det gDet) (S.degG .mel gMel) := fun l => by
    induction l with
    | nil => simp
    | cons c cs ih =>
      cases c with
      | false =>
        change totalDeg S (⟨.det, gDet⟩ ::
            (cs.map fun c => if c then ⟨.mel, gMel⟩ else ⟨.det, gDet⟩)) ≤
          (cs.length + 1) * max (S.degG .det gDet) (S.degG .mel gMel)
        rw [totalDeg_cons, Nat.add_mul, one_mul]
        dsimp only
        have := le_max_left (S.degG .det gDet) (S.degG .mel gMel)
        omega
      | true =>
        change totalDeg S (⟨.mel, gMel⟩ ::
            (cs.map fun c => if c then ⟨.mel, gMel⟩ else ⟨.det, gDet⟩)) ≤
          (cs.length + 1) * max (S.degG .det gDet) (S.degG .mel gMel)
        rw [totalDeg_cons, Nat.add_mul, one_mul]
        dsimp only
        have := le_max_right (S.degG .det gDet) (S.degG .mel gMel)
        omega
  simpa only [quartetRawWord, List.length_ofFn] using haux (List.ofFn w)

theorem evalRaw_quartetRawWord_eq_wordProd {S : SymbolicAmalgSystem} {A : Type*}
    [Ring A] [Algebra ℝ A] (R : Realization S A)
    (gDet : S.Gen .det) (gMel : S.Gen .mel) {j : ℕ} (w : Fin j → Bool) :
    evalRaw R (quartetRawWord gDet gMel w) =
      QuartetWordExpansion.wordProd (R.evalG .det gDet) (R.evalG .mel gMel) (List.ofFn w) := by
  have haux : ∀ l : List Bool,
      evalRaw R (l.map fun c => if c then ⟨.mel, gMel⟩ else ⟨.det, gDet⟩) =
        QuartetWordExpansion.wordProd (R.evalG .det gDet) (R.evalG .mel gMel) l := fun l => by
    induction l with
    | nil => rfl
    | cons c cs ih =>
      cases c <;> simp [evalRaw, QuartetWordExpansion.wordProd, ih]
  exact haux (List.ofFn w)

/-- Normalized sign-subspace matrix trace `M ↦ 6 * (M.trace / |D_p|)` as an `ℝ`-linear map. -/
def finiteSignTrace (p : ℕ) [Fact p.Prime] :
    Matrix (Spectral.localSet (ZMod p)) (Spectral.localSet (ZMod p)) ℝ →ₗ[ℝ] ℝ where
  toFun M := 6 * (M.trace / ((Spectral.localSet (ZMod p)).card : ℝ))
  map_add' M N := by rw [Matrix.trace_add, add_div, mul_add]
  map_smul' r M := by
    simp only [Matrix.trace_smul, smul_eq_mul, RingHom.id_apply]
    ring

theorem finiteSignTrace_tracial (p : ℕ) [Fact p.Prime]
    (M N : Matrix (Spectral.localSet (ZMod p)) (Spectral.localSet (ZMod p)) ℝ) :
    finiteSignTrace p (M * N) = finiteSignTrace p (N * M) := by
  change 6 * ((M * N).trace / ((Spectral.localSet (ZMod p)).card : ℝ)) =
    6 * ((N * M).trace / ((Spectral.localSet (ZMod p)).card : ℝ))
  rw [Matrix.trace_mul_comm]

/-- Table 1 Row 5 (`0.68634297`) bridge theorem via amalgamated centering bookkeeping:
reduces `paleyCliqueConst < 68634297 / 100000000` unconditionally (with `MellinUniformBound`
already discharged via `QuartetUnconditionalMellin`) directly to doubly-logarithmic marginal
convergence (`lem:marginal`) and centered cyclically alternating word decay (`lem:center`). -/
theorem paleyCliqueConst_lt_c68634297_of_amalgamated_centering
    (S : SymbolicAmalgSystem) (gDet : S.Gen .det) (gMel : S.Gen .mel)
    {Amod : Type*} [Ring Amod] [Algebra ℝ Amod]
    (Rmod : Realization S Amod) (τmod : Amod →ₗ[ℝ] ℝ)
    (htrmod : ∀ x y, τmod (x * y) = τmod (y * x))
    (hmod_single : ∀ (s : Side) (g : S.Gen s), τmod (evalCentered Rmod s g) = 0)
    (hmod_free : ∀ u : List (Sigma S.Gen), IsCyclicallyAlternating u →
      τmod (evalCenteredWord Rmod u) = 0)
    (hmod_moments : ∀ j : ℕ, 1 ≤ j →
      τmod ((Rmod.evalG .det gDet + Rmod.evalG .mel gMel) ^ j) =
        QuartetFreeMoments.quartetFreeMoment j)
    (Rp : ∀ (p : ℕ) [Fact p.Prime], p % 4 = 1 →
      Realization S (Matrix (Spectral.localSet (ZMod p)) (Spectral.localSet (ZMod p)) ℝ))
    (hRp_det : ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1),
      (Rp p hp).evalG .det gDet =
        QuartetWordExpansion.cleanQuartetA (ZMod p) (Quartet.qParamB : ℝ))
    (hRp_mel : ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1),
      (Rp p hp).evalG .mel gMel =
        QuartetWordExpansion.cleanQuartetB (ZMod p) (Quartet.qParamB : ℝ))
    (hmarg_alt : ∀ K' : ℝ, 0 < K' → ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ A₀ : ℝ, 0 < A₀ ∧
      ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N ≤ p → ∀ (hp : p % 4 = 1),
        ∀ j : ℕ, 1 ≤ j → (j : ℝ) ≤ K' * Real.log (Real.log p) →
          let Dmax := j * max (S.degG .det gDet) (S.degG .mel gMel)
          let err := (p : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (C₀ * (1 + (j : ℝ)) ^ A₀)
          (∀ b : S.Base, S.degB b ≤ Dmax →
            |finiteSignTrace p ((Rp p hp).evalB b) - τmod (Rmod.evalB b)| ≤ err) ∧
          (∀ (s : Side) (g : S.Gen s), S.degG s g ≤ Dmax →
            |finiteSignTrace p ((Rp p hp).evalG s g) - τmod (Rmod.evalG s g)| ≤ err) ∧
          (∀ u : List (Sigma S.Gen),
            IsCyclicallyAlternating u → u.length ≤ j → totalDeg S u ≤ Dmax →
            |finiteSignTrace p (evalCenteredWord (Rp p hp) u)| ≤ err)) :
    paleyCliqueConst < ((68634297 / 100000000 : ℝ) : EReal) := by
  let W : ∀ j : ℕ, (Fin j → Bool) → ℝ :=
    fun j w => τmod (evalRaw Rmod (quartetRawWord gDet gMel w))
  have hsum : ∀ j : ℕ, 1 ≤ j →
      ∑ w : Fin j → Bool, W j w = QuartetFreeMoments.quartetFreeMoment j := by
    intro j hj
    rw [← hmod_moments j hj, QuartetWordExpansion.add_pow_eq_sum_words, map_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    dsimp only [W]
    rw [evalRaw_quartetRawWord_eq_wordProd]
  refine QuartetUnconditionalMellin.paleyCliqueConst_lt_c68634297_of_word_conv W hsum ?_
  intro K' hK'
  obtain ⟨C₀, hC₀, A₀, _, N, hN⟩ := hmarg_alt K' hK'
  let A : ℝ := max A₀ 1
  let C : ℝ := C₀ + 4
  have hA_pos : 0 < A := lt_of_lt_of_le one_pos (le_max_right A₀ 1)
  have hC_pos : 0 < C := by dsimp only [C]; linarith
  refine ⟨C, hC_pos, A, hA_pos, N, fun p _ hpN hp4 j hj hlog w => ?_⟩
  obtain ⟨hbase, hgen, halt⟩ := hN p hpN hp4 j hj hlog
  have hdeg_w : totalDeg S (quartetRawWord gDet gMel w) ≤
      j * max (S.degG .det gDet) (S.degG .mel gMel) := quartetRawWord_totalDeg_le gDet gMel w
  have hlen_w : (quartetRawWord gDet gMel w).length = j := quartetRawWord_length gDet gMel w
  have herr_nn : 0 ≤ (p : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (C₀ * (1 + (j : ℝ)) ^ A₀) := by
    positivity
  have hcmp := abs_trace_sub_model_le_of_marginal_and_alt
    (Rp p hp4) (finiteSignTrace p) (finiteSignTrace_tracial p)
    Rmod τmod htrmod hmod_single hmod_free (quartetRawWord gDet gMel w)
    herr_nn herr_nn
    (fun b hb => hbase b (hb.trans hdeg_w))
    (fun s g hg => hgen s g (hg.trans hdeg_w))
    (fun u hu hlu hdu => halt u hu (hlu.trans_eq hlen_w) (hdu.trans hdeg_w))
  rw [hlen_w, evalRaw_quartetRawWord_eq_wordProd (Rp p hp4), hRp_det p hp4, hRp_mel p hp4] at hcmp
  change |finiteSignTrace p (QuartetWordExpansion.wordProd
      (QuartetWordExpansion.cleanQuartetA (ZMod p) (Quartet.qParamB : ℝ))
      (QuartetWordExpansion.cleanQuartetB (ZMod p) (Quartet.qParamB : ℝ)) (List.ofFn w)) -
      W j w| ≤ _
  refine hcmp.trans ?_
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h16e : (16 : ℝ) ≤ Real.exp 4 := by
    have h4 : (2 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) h2e 4
    have hexp4 : (Real.exp 1) ^ 4 = Real.exp 4 := by
      rw [← Real.exp_natCast_mul]
      norm_num
    rw [hexp4] at h4
    norm_num at h4
    exact h4
  have h6le : (6 : ℝ) ≤ Real.exp 4 := by linarith
  have h10le : (10 : ℝ) ^ j ≤ Real.exp (4 * (j : ℝ)) := by
    have h1 : (10 : ℝ) ^ j ≤ (Real.exp 4) ^ j :=
      pow_le_pow_left₀ (by norm_num) (by linarith) j
    have h2 : (Real.exp 4) ^ j = Real.exp (4 * (j : ℝ)) := by
      rw [← Real.exp_natCast_mul, mul_comm]
    exact h1.trans_eq h2
  have hj1_ge : (1 : ℝ) ≤ 1 + (j : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hpow_A0 : (1 + (j : ℝ)) ^ A₀ ≤ (1 + (j : ℝ)) ^ A :=
    Real.rpow_le_rpow_of_exponent_le hj1_ge (le_max_left A₀ 1)
  have hpow_1 : 1 + (j : ℝ) ≤ (1 + (j : ℝ)) ^ A := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hj1_ge (le_max_right A₀ 1)
  have hcoef : 6 * (10 : ℝ) ^ j ≤ Real.exp (4 * (1 + (j : ℝ))) := by
    calc 6 * (10 : ℝ) ^ j
        ≤ Real.exp 4 * Real.exp (4 * (j : ℝ)) :=
          mul_le_mul h6le h10le (by positivity) (Real.exp_pos _).le
      _ = Real.exp (4 * (1 + (j : ℝ))) := by rw [← Real.exp_add]; congr 1; ring
  have hcomb : 3 * (10 : ℝ) ^ j *
        (((p : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (C₀ * (1 + (j : ℝ)) ^ A₀)) +
          ((p : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (C₀ * (1 + (j : ℝ)) ^ A₀))) =
      (p : ℝ) ^ (-(1 / 2 : ℝ)) * (6 * (10 : ℝ) ^ j * Real.exp (C₀ * (1 + (j : ℝ)) ^ A₀)) := by
    ring
  rw [hcomb]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (Nat.cast_nonneg p) _)
  calc 6 * (10 : ℝ) ^ j * Real.exp (C₀ * (1 + (j : ℝ)) ^ A₀)
      ≤ Real.exp (4 * (1 + (j : ℝ))) * Real.exp (C₀ * (1 + (j : ℝ)) ^ A₀) :=
        mul_le_mul_of_nonneg_right hcoef (Real.exp_pos _).le
    _ = Real.exp (4 * (1 + (j : ℝ)) + C₀ * (1 + (j : ℝ)) ^ A₀) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (C * (1 + (j : ℝ)) ^ A) := by
        refine Real.exp_le_exp.mpr ?_
        dsimp only [C]
        nlinarith

end QuartetRow5Bridge

end Paley.FreeProb.AmalgamatedCentering
