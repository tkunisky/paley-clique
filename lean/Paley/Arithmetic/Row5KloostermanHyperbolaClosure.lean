/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinHigherNegativeMass
public import Paley.Arithmetic.MellinConvSquareLocalMonodromySeal
public import Paley.Arithmetic.Row5MaskedMobiusBlocksClosure
import all Paley.Arithmetic.Row5MellinCommutationCollapse
import all Paley.Arithmetic.Row5UnifiedClosureAndResidual
import all Paley.Arithmetic.Row5EvenInversionAndPureCovariantClosure
import all Paley.Arithmetic.Row5TwoUShiftedLegendre
import all Paley.Arithmetic.Row5PureCovariantMarginalClosure
import all Paley.Arithmetic.Toolkit.AdmissiblePaths
import all Paley.Arithmetic.Row5ArbitraryDegreeMobiusClosure
import all Paley.Arithmetic.Row5TwoPermMellinClosure
public import Paley.Arithmetic.WeilQuadraticPolyBound
public import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.NumberTheory.LegendreSymbol.Complex
import Mathlib.Tactic

/-!
# Kloosterman sums and two permutations in Row 5

Averaging over all translates of the additive polynomial avoids choosing trace
representatives. Each translate gives a squarefree polynomial of degree twice
the base field size. Quadratic extension then divides the excess over the
normalized bound by four at each descent.

On the additive plane, hyperbola averaging gives the estimate for the two
distinct reflections. The other two new representatives share a quadratic
change of variables. A conference matrix controls the resulting sums.

An inverse pair can retain a diagonal term. The cut theorem controls it for
every positive Mellin singleton using the spectral bound and the unsigned
Chebyshev recurrence. The exponential dependence on degree is allowed by
open-word cancellation.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.Arithmetic.Row5KloostermanHyperbolaClosurePush

open Finset Polynomial

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- The additive character is evaluated only on the multiplicative torus. -/
def kloosterman (ψ : AddChar K ℂ) (a b : K) : ℂ :=
  ∑ u : Kˣ, ψ (a * u.val + b * u.val⁻¹)

variable {ψ : AddChar K ℂ} {a b : K}

private theorem unitsSum (f : K → ℂ) (h : f 0 = 0) :
    ∑ x : Kˣ, f x.val = ∑ x : K, f x := by
  refine Fintype.sum_of_injective Units.val Units.val_injective _ _ (fun x hx ↦ ?_) fun _ ↦ rfl
  by_cases hx' : x = 0
  · exact hx' ▸ h
  exact (hx ⟨Units.mk0 x hx', rfl⟩).elim

omit [DecidableEq K] in
private theorem ortho (hψ : ψ ≠ 1) (ha : a ≠ 0) : ∑ x, ψ (a * x) = 0 :=
  (Equiv.sum_comp (Equiv.mulLeft₀ a ha) ψ).trans (AddChar.sum_eq_zero_of_ne_one hψ)

theorem kloosterman_zero_right (hψ : ψ ≠ 1) (ha : a ≠ 0) : kloosterman ψ a 0 = -1 := by
  classical
  have h := unitsSum (fun x => ψ (a * x) - if x = 0 then 1 else 0) (by simp)
  simpa [kloosterman, sum_sub_distrib, ortho hψ ha] using h

theorem kloosterman_zero_left (hψ : ψ ≠ 1) (hb : b ≠ 0) : kloosterman ψ 0 b = -1 := by
  refine Eq.trans ?_ (kloosterman_zero_right hψ hb)
  exact Fintype.sum_equiv (Equiv.inv Kˣ) _ _ fun u => by simp

theorem kloosterman_zero_zero (ψ : AddChar K ℂ) :
    kloosterman ψ 0 0 = Fintype.card K - (1 : ℂ) := by
  classical
  simp [kloosterman, Fintype.card_units, Nat.cast_sub (Fintype.card_pos (α := K))]

theorem kloosterman_conj (ψ : AddChar K ℂ) (a b : K) :
    starRingEnd ℂ (kloosterman ψ a b) = kloosterman ψ a b := by
  unfold kloosterman
  rw [map_sum]
  exact Fintype.sum_equiv (Equiv.neg Kˣ) _ _ fun u => by
    simp [← AddChar.map_neg_eq_conj, add_comm]

private theorem squares (hk : ringChar K ≠ 2) (f : K → ℂ) :
    ∑ y : K, f (y ^ 2) = ∑ t : K, ((quadraticChar K t : ℂ) + 1) * f t := by
  classical
  rw [← sum_fiberwise univ (fun y : K => y ^ 2)]
  refine sum_congr rfl fun t _ => ?_
  have e : (↑(univ.filter fun y : K => y ^ 2 = t).card : ℂ) =
      (quadraticChar K t : ℂ) + 1 := by
    have h := congrArg (Int.cast (R := ℂ)) (quadraticChar_card_sqrts hk t)
    simpa [Set.toFinset_ofPred] using h
  rw [← e, ← nsmul_eq_mul, ← sum_const]
  exact sum_congr rfl fun y hy => congrArg f (mem_filter.mp hy).2

omit [DecidableEq K] in
private theorem splitPair (hk : ringChar K ≠ 2) (f : K → K → ℂ) :
    ∑ u, ∑ v, f (u + v) (u * v) =
      ∑ x, ∑ y, f (2 * x) (x ^ 2 - y ^ 2) := by
  have h := Ring.two_ne_zero hk
  let e : K × K ≃ K × K :=
    { toFun := fun p => (p.1 + p.2, p.1 - p.2)
      invFun := fun p => ((p.1 + p.2) / 2, (p.1 - p.2) / 2)
      left_inv := fun p => by ext <;> dsimp <;> field_simp <;> ring
      right_inv := fun p => by ext <;> dsimp <;> field_simp <;> ring }
  symm
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv e _ _ fun p => by dsimp [e]; congr 1 <;> ring

theorem kloosterman_discriminant (hk : ringChar K ≠ 2) (hψ : ψ ≠ 1)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    kloosterman ψ a b =
      ∑ x : K, ψ (2 * a * x) * (quadraticChar K (x ^ 2 - b / a) : ℂ) := by
  let f := fun s n : K => if n = b / a then ψ (a * s) else 0
  have h : b / a ≠ 0 := div_ne_zero hb ha
  have hu (u : Kˣ) : ∑ v, f (u.val + v) (u.val * v) =
      ψ (a * u.val + b * u.val⁻¹) := by
    rw [sum_eq_single (b / a / u.val)]
    · dsimp [f]
      rw [ite_eq_left (by field_simp)]
      congr 1
      field_simp
    · intro v _ hv
      exact ite_eq_right fun e => hv ((eq_div_iff u.ne_zero).mpr ((mul_comm ..).trans e))
    · simp
  rw [kloosterman, ← sum_congr rfl (fun u _ => hu u),
    unitsSum (fun u => ∑ v, f (u + v) (u * v)) (by simp [f, Ne.symm h]), splitPair hk f]
  have hz := ortho hψ (mul_ne_zero (Ring.two_ne_zero hk) ha)
  rw [← add_zero (∑ x : K, ψ (2 * a * x) * _), ← hz, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [squares hk (fun t => f (2 * x) (x ^ 2 - t)), sum_eq_single (x ^ 2 - b / a)]
  · simp [f, show a * (2 * x) = 2 * a * x by ring]
    ring
  · intro t _ ht
    simp [f, show x ^ 2 - t ≠ b / a from fun e => ht (by linear_combination -e)]
  · simp

/-- The derivative is minus twice the inner polynomial, giving an explicit Bézout identity. -/
private theorem translateBound (hk : ringChar K ≠ 2) {q : ℕ} (hq : 1 < q)
    (hc : (q : K) = 0) {d : K} (hd : d ≠ 0) (v : K) :
    ‖∑ x : K, (quadraticChar K ((x ^ q - x + v) ^ 2 - d) : ℂ)‖ ≤
      ((2 * q - 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card K) := by
  let T : K[X] := X ^ q - X + C v
  have ht : T.natDegree = q := by
    have he : (X ^ q - X : K[X]).natDegree = q := by
      rw [natDegree_sub_eq_left_of_natDegree_lt (by simpa using hq), natDegree_X_pow]
    unfold T
    rw [natDegree_add_eq_left_of_natDegree_lt (by simp [he]; omega), he]
  have hdeg : (T ^ 2 - C d).natDegree = 2 * q := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by simp [ht]; omega), natDegree_pow, ht]
  have hsep : (T ^ 2 - C d).Separable := by
    change IsCoprime _ _
    have e : derivative T = -1 := by simp [T, derivative_X_pow, hc]
    rw [derivative_sub, derivative_C, sub_zero, derivative_pow, e]
    refine ⟨-C d⁻¹, -(C (2 : K)⁻¹ * C d⁻¹ * T), ?_⟩
    have h₁ : C d⁻¹ * C d = 1 := by rw [← map_mul, inv_mul_cancel₀ hd, map_one]
    have h₂' : C (2 : K)⁻¹ * C 2 = 1 := by
      rw [← map_mul, inv_mul_cancel₀ (Ring.two_ne_zero hk), map_one]
    norm_num
    linear_combination h₁ + C d⁻¹ * T ^ 2 * h₂'
  have h := WeilQuadraticPolyBound.norm_sum_quadraticChar_squarefree_le hk
    hsep.squarefree (by omega)
  simpa [hdeg, T, eval_sub, eval_add] using h

/-- Sum first over translates, on which the character supplies the constant weight.
Interchanging the sums gives one copy of the original sum per field element. -/
private theorem uniform (hk : ringChar K ≠ 2) (hψ : ψ ≠ 1) (ha : a ≠ 0) (hb : b ≠ 0)
    {q : ℕ} (hq : 1 < q) (hc : (q : K) = 0)
    (hi : ∀ x : K, ψ (2 * a * (x ^ q - x)) = 1) :
    ‖kloosterman ψ a b‖ ≤ ((2 * q - 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card K) := by
  let f := fun x : K => (quadraticChar K (x ^ 2 - b / a) : ℂ)
  have e (x : K) : ∑ v : K, ψ (2 * a * v) * f (x ^ q - x + v) = kloosterman ψ a b := by
    rw [kloosterman_discriminant hk hψ ha hb]
    refine Fintype.sum_equiv (Equiv.addLeft (x ^ q - x)) _ _ fun v => ?_
    simp [mul_add, AddChar.map_add_eq_mul, hi, f]
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α := ℝ) |>.mpr (Fintype.card_pos (α := K)))
  rw [← Complex.norm_natCast, ← norm_mul, ← nsmul_eq_mul, ← card_univ, ← sum_const]
  rw [← sum_congr rfl (fun x _ => e x)]
  rw [sum_comm]
  refine (norm_sum_le ..).trans ?_
  simp only [← mul_sum, norm_mul, AddChar.norm_apply, one_mul]
  exact (sum_le_card_nsmul _ _ _ fun v _ => translateBound hk hq hc (div_ne_zero hb ha) v).trans
    (by simp)

omit [DecidableEq K] in
/-- The split and nonsplit quadratic fibres together count every value twice. -/
private theorem complement (hk : ringChar K ≠ 2) {d : K} (hd : ¬ IsSquare d)
    (f : K → ℂ) :
    (∑ y : K, f (y ^ 2)) + (∑ y : K, f (d * y ^ 2)) = 2 * ∑ t, f t := by
  classical
  have hd0 : d ≠ 0 := fun h => hd ⟨0, by simp [h]⟩
  rw [squares hk, squares hk (fun t => f (d * t)),
    ← Equiv.sum_comp (Equiv.mulLeft₀ d hd0) (fun t => ((quadraticChar K t : ℂ) + 1) * f t),
    ← Equiv.sum_comp (Equiv.mulLeft₀ d hd0) f, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  simp [map_mul, quadraticChar_neg_one_iff_not_isSquare.mpr hd]
  ring

private def phase (ψ : AddChar K ℂ) (a b s n : K) : ℂ :=
  if n = 0 then 0 else ψ ((a + b / n) * s)

private theorem splitSum (hk : ringChar K ≠ 2) (ψ : AddChar K ℂ) (a b : K) :
    kloosterman ψ a b ^ 2 =
      ∑ x : K, ∑ y : K, phase ψ a b (2 * x) (x ^ 2 - y ^ 2) := by
  rw [← splitPair hk, pow_two, kloosterman, sum_mul,
    ← unitsSum (fun u => ∑ v, phase ψ a b (u + v) (u * v)) (by simp [phase])]
  refine sum_congr rfl fun u _ => ?_
  rw [mul_sum, ← unitsSum (fun v => phase ψ a b (u.val + v) (u.val * v)) (by simp [phase])]
  refine sum_congr rfl fun v _ => ?_
  rw [← AddChar.map_add_eq_mul, phase, ite_eq_right (mul_ne_zero u.ne_zero v.ne_zero)]
  congr 1
  field_simp
  ring

private theorem phaseTotal (hk : ringChar K ≠ 2) (hψ : ψ ≠ 1) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∑ x : K, ∑ t : K, phase ψ a b (2 * x) (x ^ 2 - t) = Fintype.card K := by
  have e (x : K) : ∑ t : K, phase ψ a b (2 * x) (x ^ 2 - t) =
      ∑ n, phase ψ a b (2 * x) n := Equiv.sum_comp (Equiv.subLeft (x ^ 2)) _
  simp_rw [e]
  rw [sum_comm, sum_eq_single (-b / a)]
  · have hn : -b / a ≠ 0 := div_ne_zero (neg_ne_zero.mpr hb) ha
    have hz : a + b / (-b / a) = 0 := by field_simp; ring
    simp [phase, hn, hz]
  · intro n _ hn
    by_cases h : n = 0
    · simp [phase, h]
    have hz : a + b / n ≠ 0 := by
      intro he
      apply hn
      field_simp at he ⊢
      linear_combination he
    simpa [phase, h, mul_assoc] using ortho hψ (mul_ne_zero hz (Ring.two_ne_zero hk))
  · simp

section Extension

open QuadraticAlgebra

variable {d : K} [Fact (¬ IsSquare d)]
local notation "E" => QuadraticAlgebra K d 0
local notation "ι" => algebraMap K E

/-- Pullback along the trace of the quadratic algebra. -/
def liftChar (d : K) (ψ : AddChar K ℂ) : AddChar (QuadraticAlgebra K d 0) ℂ :=
  ψ.compAddMonoidHom trace.toAddMonoidHom

variable [Fintype (QuadraticAlgebra K d 0)] [DecidableEq (QuadraticAlgebra K d 0)]

private theorem liftSum (ψ : AddChar K ℂ) (a b : K) :
    kloosterman (liftChar d ψ) (ι a) (ι b) =
      ∑ x : K, ∑ y : K, phase ψ a b (2 * x) (x ^ 2 - d * y ^ 2) := by
  let f := fun z : E => phase ψ a b (trace z) (norm z)
  have h : f 0 = 0 := by simp [f, phase]
  refine Eq.trans ?_ ((unitsSum f h).trans ?_)
  · refine sum_congr rfl fun u _ => ?_
    have hn : norm u.val ≠ 0 := mt norm_eq_zero_iff_eq_zero.mp u.ne_zero
    change ψ (trace (ι a * u.val + ι b * u.val⁻¹)) = phase _ _ _ _ _
    rw [phase, ite_eq_right hn, QuadraticAlgebra.inv_def, ← Algebra.smul_def, ← Algebra.smul_def]
    simp [div_eq_mul_inv]
    ring_nf
  · rw [← Equiv.sum_comp (equivProd d 0).symm f, Fintype.sum_prod_type]
    simp [f, equivProd, trace_def, norm_def, pow_two, mul_assoc]

theorem kloosterman_double (hk : ringChar K ≠ 2) (hψ : ψ ≠ 1) (ha : a ≠ 0) (hb : b ≠ 0) :
    kloosterman ψ a b ^ 2 + kloosterman (liftChar d ψ) (ι a) (ι b) =
      2 * Fintype.card K := by
  rw [liftSum, splitSum hk, ← sum_add_distrib, ← phaseTotal hk hψ ha hb, mul_sum]
  exact sum_congr rfl fun x _ =>
    complement hk (Fact.out : ¬ IsSquare d) (fun t => phase ψ a b (2 * x) (x ^ 2 - t))

end Extension

private theorem descend {x y : ℂ} {r c : ℝ} (hr : 0 < r) (hc : 0 ≤ c)
    (he : x ^ 2 + y = 2 * (r : ℂ) ^ 2) (hy : ‖y‖ ≤ (2 + c) * r ^ 2) :
    ‖x‖ ≤ (2 + c / 4) * r := by
  have h := norm_sub_le (2 * (r : ℂ) ^ 2) y
  rw [← eq_sub_of_add_eq he, norm_pow, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hr, Complex.norm_ofNat] at h
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith [sq_nonneg (c * r / 4)]

open QuadraticAlgebra in
private theorem iterateBound (q : ℕ) (hq : 1 < q) (n : ℕ)
    (hk : ringChar K ≠ 2) (hψ : ψ ≠ 1) (ha : a ≠ 0) (hb : b ≠ 0)
    (hp : ∃ r : ℕ, q = ringChar K ^ (r + 1))
    (hi : ∀ x : K, ψ (2 * a * (x ^ q - x)) = 1) :
    ‖kloosterman ψ a b‖ ≤ (2 + (2 * (q : ℝ)) / 4 ^ n) * Real.sqrt (Fintype.card K) := by
  induction n generalizing K with
  | zero =>
    obtain ⟨r, hr⟩ := hp
    have hc : (q : K) = 0 := by
      rw [hr, Nat.cast_pow, CharP.cast_eq_zero K (ringChar K), zero_pow (by omega)]
    refine (uniform hk hψ ha hb hq hc hi).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    rw [pow_zero, div_one]
    exact (Nat.cast_le.mpr (Nat.sub_le (2 * q) 1)).trans (by push_cast; linarith)
  | succ n ih =>
    obtain ⟨d, hd⟩ := FiniteField.exists_nonsquare hk
    let : Fact (¬ IsSquare d) := ⟨hd⟩
    let L := QuadraticAlgebra K d 0
    let : Fintype L := Fintype.ofEquiv (K × K) (equivProd d 0).symm
    classical
    let i := algebraMap K L
    have hchar : ringChar K = ringChar L := Algebra.ringChar_eq K L
    have hψ' : liftChar d ψ ≠ 1 := by
      intro e
      apply hψ
      ext x
      have h : ψ (trace (i (x / 2))) = 1 := DFunLike.congr_fun e (i (x / 2))
      rw [trace_algebraMap, mul_div_cancel₀ _ (Ring.two_ne_zero hk)] at h
      exact h
    have ht (z : L) : trace (z ^ q) = trace z ^ q := by
      apply i.injective
      unfold i
      rw [map_pow (algebraMap K L), algebraMap_trace_eq_add_star,
        algebraMap_trace_eq_add_star, star_pow]
      obtain ⟨r, hr⟩ := hp
      obtain ⟨_, hprime, _⟩ := FiniteField.card L (ringChar L)
      let : Fact (ringChar L).Prime := ⟨hprime⟩
      rw [hr, hchar, add_pow_expChar_pow]
    have hi' (z : L) : liftChar d ψ (2 * i a * (z ^ q - z)) = 1 := by
      change ψ (trace _) = 1
      rw [← map_ofNat i 2, ← map_mul, ← Algebra.smul_def, map_smul, map_sub, ht]
      exact hi _
    rw [hchar] at hp
    have h := ih (hchar ▸ hk) hψ' ((_root_.map_ne_zero i).mpr ha)
      ((_root_.map_ne_zero i).mpr hb) hp hi'
    have hcard : Fintype.card L = Fintype.card K ^ 2 := by
      rw [Fintype.card_congr (equivProd d 0), Fintype.card_prod, pow_two]
    change ‖kloosterman _ _ _‖ ≤ _ * Real.sqrt (Fintype.card L) at h
    rw [hcard, Nat.cast_pow, Real.sqrt_sq (by positivity)] at h
    rw [pow_succ, ← div_div]
    refine descend (y := kloosterman (liftChar d ψ) (i a) (i b))
      (by positivity) (by positivity) ?_ ?_
    · rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity), Complex.ofReal_natCast]
      exact kloosterman_double (d := d) hk hψ ha hb
    · rw [Real.sq_sqrt (by positivity)]
      exact h

open Filter
/-- The Weil bound via successive quadratic extensions. -/
theorem abs_kloosterman_le_two_sqrt (hk : ringChar K ≠ 2) (hψ : ψ ≠ 1)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    ‖kloosterman ψ a b‖ ≤ 2 * Real.sqrt (Fintype.card K) := by
  obtain ⟨r, _, hr⟩ := FiniteField.card K (ringChar K)
  have hp : ∃ s : ℕ, Fintype.card K = ringChar K ^ (s + 1) :=
    ⟨r.val - 1, by rw [Nat.sub_add_cancel r.pos, hr]⟩
  have h := iterateBound (ψ := ψ) (a := a) (b := b)
    (Fintype.card K) Fintype.one_lt_card
  have ht := (tendsto_const_nhds (x := (2 : ℝ))).add
    (tendsto_const_nhds (x := 2 * (Fintype.card K : ℝ)) |>.div_atTop
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 4)))
  rw [add_zero] at ht
  exact ge_of_tendsto (ht.mul_const _) (Filter.Eventually.of_forall fun n =>
    h n hk hψ ha hb hp (fun x => by simp [FiniteField.pow_card]))

open Paley.FreeProb Row5ExactFrozen Row5ResidualSingleMellin Row5AllSingleUClosed
open Row5TwoUCollapse AppendixAAdmissible AppendixAMellinStep AppendixAMellinMulti
open Paley.FreeProb.Row5PunctureAndRuleCombinatorics AppendixAColumnL2 AppendixAL2
open MellinOnlyPathClassification Paley.FreeProb.Row5FromMellinOnlyOpenWord
open Row5PureCovariantMarginalClosure
open Row5UnifiedClosureAndResidualPush

open Row5MellinCommutationCollapsePush Row5TwoUShiftedLegendre
open Row5OddInversionCovarianceClosure MellinOpenWord

open Row5CycleWitnessAndBalancedCovClosure Row5TwoPermMellinClosurePush

open Row5ArbitraryDegreeMobiusClosurePush

section Fourier
local notation "q" => (Fintype.card K : ℝ)
local notation "N" => (Fintype.card Kˣ : ℝ)

private def dot (p x : K × K) := p.1 * x.1 + p.2 * x.2

private def ft (ψ : AddChar K ℂ) (F : K × K → ℝ) (p : K × K) :=
  ∑ x, (F x : ℂ) * ψ (dot p x)

omit [DecidableEq K] in
private theorem orthPlane (hψ : ψ ≠ 1) (x : K × K) [DecidableEq (K × K)] :
    ∑ p : K × K, ψ (dot p x) =
      if x = 0 then (Fintype.card K : ℂ) ^ 2 else 0 := by
  classical
  have e (t : K) : ∑ a, ψ (a * t) = if t = 0 then (Fintype.card K : ℂ) else 0 := by
    split
    · next h => simp [h]
    · next h => simpa [mul_comm] using ortho hψ h
  rw [Fintype.sum_prod_type]
  simp only [dot, AddChar.map_add_eq_mul, ← mul_sum, ← sum_mul, e]
  by_cases h : x.1 = 0 <;> by_cases k : x.2 = 0 <;>
    simp [h, k, Prod.ext_iff, pow_two]

omit [DecidableEq K] in
private theorem correlation (hψ : ψ ≠ 1) (F G : K × K → ℝ) (t : K × K) :
    ∑ p, ft ψ F p * starRingEnd ℂ (ft ψ G p) * ψ (-dot p t) =
      (Fintype.card K : ℂ) ^ 2 * ∑ x, (F x : ℂ) * G (x - t) := by
  classical
  have e (p x y : K × K) :
      F x * ψ (dot p x) * starRingEnd ℂ (G y * ψ (dot p y)) * ψ (-dot p t) =
        (F x * (G y : ℂ)) * ψ (dot p (x - t - y)) := by
    rw [map_mul, Complex.conj_ofReal, ← AddChar.map_neg_eq_conj,
      show dot p (x - t - y) = dot p x + -dot p y + -dot p t by simp [dot]; ring,
      AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
    ring
  simp only [ft, map_sum, sum_mul]
  simp only [mul_sum, sum_mul, e]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  simp only [← mul_sum, orthPlane hψ, sub_eq_zero]
  simp [mul_ite]
  ring

omit [DecidableEq K] in
private theorem parseval (hψ : ψ ≠ 1) (F : K × K → ℝ) :
    ∑ p, ‖ft ψ F p‖ ^ 2 = q ^ 2 * ∑ x, F x ^ 2 := by
  have h := correlation hψ F F 0
  apply Complex.ofReal_injective
  simpa [dot, Complex.mul_conj, Complex.normSq_eq_norm_sq, sq] using h

private def torus (u : Kˣ) : K × K := (u.val, u.val⁻¹)

private theorem average (hψ : ψ ≠ 1) (F G : K × K → ℝ) :
    ∑ p : K × K, ft ψ F p * starRingEnd ℂ (ft ψ G p) * kloosterman ψ p.1 p.2 =
      (Fintype.card K : ℂ) ^ 2 * ∑ u : Kˣ, ∑ x, (F x : ℂ) * G (x - torus u) := by
  rw [mul_sum]
  simp_rw [← correlation hψ]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [← mul_sum, ← kloosterman_conj, kloosterman, map_sum]
  simp only [torus, dot, AddChar.map_neg_eq_conj]

private theorem multiplier (hk : ringChar K ≠ 2) (hψ : ψ ≠ 1) (p : K × K) (hp : p ≠ 0) :
    ‖kloosterman ψ p.1 p.2‖ ≤ 2 * Real.sqrt q := by
  have h : 1 ≤ q := by exact_mod_cast Fintype.card_pos
  have h' := Real.one_le_sqrt.mpr h
  by_cases ha : p.1 = 0
  · have hb : p.2 ≠ 0 := fun e => hp (Prod.ext ha e)
    rw [ha, kloosterman_zero_left hψ hb, norm_neg, norm_one]
    linarith
  by_cases hb : p.2 = 0
  · rw [hb, kloosterman_zero_right hψ ha, norm_neg, norm_one]
    linarith
  exact abs_kloosterman_le_two_sqrt hk hψ ha hb

private def control (F : K × K → ℝ) (M : ℝ) : Prop :=
  0 ≤ M ∧ |∑ x, F x| ≤ N * M ∧ ∑ x, F x ^ 2 ≤ N * M ^ 2

private theorem fourierBound (hk : ringChar K ≠ 2) (hψ : ψ ≠ 1)
    {F G : K × K → ℝ} {M L : ℝ} (hf : control F M) (hg : control G L) :
    ‖∑ p : K × K, ft ψ F p * starRingEnd ℂ (ft ψ G p) * kloosterman ψ p.1 p.2‖ ≤
      N ^ 3 * M * L + 2 * Real.sqrt q * (q ^ 2 * N * M * L) := by
  have hm := hf.1
  have hl := hg.1
  have cs : ∑ p, ‖ft ψ F p‖ * ‖ft ψ G p‖ ≤ q ^ 2 * N * M * L := by
    apply le_of_sq_le_sq _ (by positivity)
    refine (sum_mul_sq_le_sq_mul_sq univ _ _).trans ?_
    rw [parseval hψ, parseval hψ]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hf.2.2 (sq_nonneg q))
      (mul_le_mul_of_nonneg_left hg.2.2 (sq_nonneg q)) (by positivity) (by positivity)).trans ?_
    exact le_of_eq (by ring)
  have hz (H : K × K → ℝ) : ‖ft ψ H 0‖ = |∑ x, H x| := by
    simp [ft, dot, ← Complex.ofReal_sum]
  refine (norm_sum_le ..).trans ?_
  simp only [norm_mul, RCLike.norm_conj]
  refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_left cs
    (by positivity : 0 ≤ 2 * Real.sqrt q)) (N ^ 3 * M * L))
  rw [mul_sum, ← sum_ite_eq' univ (0 : K × K) (fun _ => N ^ 3 * M * L) |>.trans
    (ite_eq_left (mem_univ _)), ← sum_add_distrib]
  refine sum_le_sum fun p _ => ?_
  by_cases hp : p = 0
  · subst p
    rw [ite_eq_left rfl, hz, hz]
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    have h0 : ‖kloosterman ψ (0 : K × K).1 0‖ = N := by
      simp [kloosterman]
    rw [show (0 : K × K).2 = 0 from rfl, h0]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul hf.2.1 hg.2.1
      (abs_nonneg _) (by positivity)) (by positivity : 0 ≤ N)).trans ?_
    exact le_of_eq (by ring)
  rw [ite_eq_right hp, zero_add, mul_comm (2 * _)]
  exact mul_le_mul_of_nonneg_left (multiplier hk hψ p hp) (by positivity)
private def plane (f : Kˣ → ℝ) (p : K × K) := extZero f (p.1 * p.2)

private theorem planeSum (f : Kˣ → ℝ) (φ : ℝ → ℝ) (h : φ 0 = 0) :
    ∑ p, φ (plane f p) = N * ∑ u, φ (f u) := by
  rw [Fintype.sum_prod_type]
  have e (x : K) (hx : x ≠ 0) :
      ∑ y, φ (plane f (x, y)) = ∑ u, φ (f u) := by
    unfold plane
    refine (Equiv.sum_comp (Equiv.mulLeft₀ x hx) (fun t => φ (extZero f t))).trans ?_
    simpa [ext_unit, show extZero f 0 = 0 by simp [extZero], h] using
      (sum_units_eq_sub (fun t => φ (extZero f t))).symm
  have hz : ∑ y : K, φ (plane f (0, y)) = 0 := by simp [plane, extZero, h]
  rw [← sub_zero (∑ x : K, ∑ y : K, φ (plane f (x, y))), ← hz,
    ← sum_units_eq_sub (fun x => ∑ y, φ (plane f (x, y)))]
  simp [e _ (Units.ne_zero _)]

private theorem planeControl {f : Kˣ → ℝ} {M : ℝ}
    (hf : Quartet.matOpNormLe (convMat f) M) : control (plane f) M := by
  refine ⟨hf.1, ?_, ?_⟩
  · rw [planeSum f (fun x => x) rfl, abs_mul, abs_of_nonneg (by positivity : 0 ≤ N)]
    exact mul_le_mul_of_nonneg_left (abs_sum_le_of_matOpNormLe_convMat hf) (by positivity)
  · rw [planeSum f (fun t => t ^ 2) (by simp)]
    exact mul_le_mul_of_nonneg_left (sum_sq_le_of_matOpNormLe_convMat hf) (by positivity)

private theorem planeInvariant (f g : Kˣ → ℝ) (u : Kˣ) :
    ∑ x, plane f x * plane g (x - torus u) =
      ∑ x, plane f x * plane g (x - (1, 1)) := by
  symm
  refine Fintype.sum_equiv ((Equiv.mulLeft₀ u.val u.ne_zero).prodCongr
    (Equiv.mulLeft₀ u.val⁻¹ (inv_ne_zero u.ne_zero))) _ _ fun x => ?_
  simp only [plane, torus, Prod.fst_sub, Prod.snd_sub, Equiv.prodCongr_apply,
    Equiv.mulLeft₀_apply, Prod.map_fst, Prod.map_snd]
  have hu := u.ne_zero
  rw [show u.val * x.1 * (u.val⁻¹ * x.2) = x.1 * x.2 by field_simp,
    show (u.val * x.1 - u.val) * (u.val⁻¹ * x.2 - u.val⁻¹) =
      (x.1 - 1) * (x.2 - 1) by field_simp]

local notation "R" => permTorusMat K permRr
local notation "J" => permTorusMat K permRj

private theorem reflect (H : Matrix Kˣ Kˣ ℝ) (h : K → K → ℝ)
    (he : ∀ x y : Kˣ, H x y = h x y) (hz : ∀ x, h 0 x = 0) (hz' : ∀ x, h x 0 = 0)
    (x y : Kˣ) : (R * H * R) x y = h (1 - x) (1 - y) := by
  have aux (v : Kˣ) : (R * H) x v = h (1 - x) v := by
    rw [Matrix.mul_apply]
    simp only [AppendixASheaf.permTorusMat_permRr_apply, ite_mul, one_mul, zero_mul, he]
    by_cases hx : 1 - x.val = 0
    · simp [hx, Units.ne_zero, hz]
    let u := Units.mk0 _ hx
    rw [sum_eq_single u
      (fun w _ hw => ite_eq_right fun e : w.val = 1 - x => hw (Units.ext e)) (by simp)]
    exact ite_eq_left rfl
  have hr (w : Kˣ) : R w y = if w.val = 1 - y then 1 else 0 := by
    rw [← Matrix.transpose_apply (R), permTorusMat_transpose,
      show permRr⁻¹ = permRr by decide, AppendixASheaf.permTorusMat_permRr_apply]
  rw [Matrix.mul_apply]
  simp only [hr, mul_ite, mul_one, mul_zero, aux]
  by_cases hy : 1 - y.val = 0
  · simp [hy, Units.ne_zero, hz']
  let u := Units.mk0 _ hy
  rw [sum_eq_single u
    (fun w _ hw => ite_eq_right fun e : w.val = 1 - y => hw (Units.ext e)) (by simp)]
  exact ite_eq_left rfl

private theorem tracePlane (f g : Kˣ → ℝ) :
    (convMat f * R * convMat g * permTorusMat K permRx).trace =
      ∑ x, plane f x * plane (fun u => g u⁻¹) (x - (1, 1)) := by
  let k := fun u => g u⁻¹
  have he (x y : Kˣ) : (convMat g * J) x y = extZero k (x.val * y.val) := by
    rw [mul_permRj_apply, ← Units.val_mul, ext_unit]
    simp [convMat, k]
  have e := reflect (convMat g * J) (fun x y => extZero k (x * y)) he
    (by simp [extZero]) (by simp [extZero])
  have h (y z : K) : (y - 1) * (z - 1) = (1 - y) * (1 - z) := by ring
  rw [show permRx = permRj * permRr * permRj by decide, perm_j, j_perm,
    show convMat f * R * convMat g * (J * R * J) =
      convMat f * (R * (convMat g * J) * R * J) by simp only [Matrix.mul_assoc],
    Matrix.trace, Fintype.sum_prod_type, sum_comm (f := fun y z : K =>
      plane f (y, z) * plane k ((y, z) - (1, 1)))]
  simp only [Matrix.diag_apply]
  let t := fun z y : K => extZero f (y * z) * extZero k ((1 - y) * (1 - z))
  change _ = ∑ z : K, ∑ y : K, extZero f (y * z) * extZero k ((y - 1) * (z - 1))
  simp_rw [h]
  have tz : ∑ y, t 0 y = 0 := by simp [t, extZero]
  have ty (z : K) : t z 0 = 0 := by simp [t, extZero]
  have et (z : K) : ∑ y, t z y = ∑ y : Kˣ, t z y := by rw [sum_units_eq_sub, ty, sub_zero]
  have ez := sum_units_eq_sub (fun z => ∑ y, t z y)
  rw [tz, sub_zero] at ez
  rw [← ez]
  refine Fintype.sum_equiv (Equiv.inv Kˣ) _ _ fun x => ?_
  rw [et]
  rw [Matrix.mul_apply]
  refine sum_congr rfl fun y _ => ?_
  rw [mul_permRj_apply, e]
  simp only [t, Equiv.inv_apply, ← Units.val_mul, ext_unit]
  rfl

private theorem numeric (hq : Fintype.card K % 4 = 1) :
    N / q ^ 2 + 2 * Real.sqrt q / N ≤ 3 / Real.sqrt q := by
  have h5 : (5 : ℝ) ≤ q := five_le_card hq
  have hq0 : 0 < q := by positivity
  have hr : 0 < Real.sqrt q := by positivity
  have hr2 : 2 ≤ Real.sqrt q := by
    rw [Real.le_sqrt (by norm_num) hq0.le]
    linarith
  rw [card_units_real hq]
  have h : (q - 1) / q ^ 2 ≤ (1 / 2) / Real.sqrt q := by
    rw [div_le_div_iff₀ (by positivity) hr]
    nlinarith [mul_nonneg hq0.le (sub_nonneg.mpr
      (show 2 * Real.sqrt q ≤ q by nlinarith [Real.sq_sqrt hq0.le]))]
  rw [mul_div_assoc]
  linarith [sqrt_div_card_sub_one_le hq, show (1 / 2) / Real.sqrt q +
    2 * (5 / 4 / Real.sqrt q) = 3 / Real.sqrt q by ring]

variable {f g : Kˣ → ℝ} {M L : ℝ}

theorem abs_trace_conv_Rr_conv_Rx_le_frequencies (hq : Fintype.card K % 4 = 1)
    (hf : Quartet.matOpNormLe (convMat f) M) (hg : Quartet.matOpNormLe (convMat g) L) :
    |(convMat f * R * convMat g * permTorusMat K permRx).trace| / N ≤
      M * L * (N / q ^ 2 + 2 * Real.sqrt q / N) := by
  let ψ := AddChar.FiniteField.primitiveChar_to_Complex K
  have hψ : ψ ≠ 1 := by
    have h := AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive K (one_ne_zero (α := K))
    simpa [ψ] using h
  have hg' := matOpNormLe_transpose hg
  rw [Row5ArbitraryDegreeMobiusClosurePush.trans] at hg'
  have h := fourierBound (Basic.ringChar_ne_two_of_card_mod_four hq) hψ
    (planeControl hf) (planeControl hg')
  rw [average hψ] at h
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_sum, planeInvariant, sum_const, card_univ,
    nsmul_eq_mul, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_real,
    Real.norm_eq_abs] at h
  rw [tracePlane]
  have hn : 0 < N := card_units_real_pos
  apply le_of_mul_le_mul_left _ (show 0 < q ^ 2 * N ^ 2 by positivity)
  convert h using 1 <;> field_simp

theorem abs_trace_conv_Rr_conv_Rx_le (hq : Fintype.card K % 4 = 1)
    (hf : Quartet.matOpNormLe (convMat f) M) (hg : Quartet.matOpNormLe (convMat g) L) :
    |(convMat f * R * convMat g * permTorusMat K permRx).trace| / N ≤
      3 * M * L / Real.sqrt q := by
  refine (abs_trace_conv_Rr_conv_Rx_le_frequencies hq hf hg).trans ?_
  exact (mul_le_mul_of_nonneg_left (numeric hq) (mul_nonneg hf.1 hg.1)).trans
    (le_of_eq (by ring))

theorem abs_openPathNormTrace_nextHarderWitnessPath (hq : Fintype.card K % 4 = 1) :
    |openPathNormTrace K hq nextHarderWitnessPath| ≤ 27 / Real.sqrt q := by
  have hc := balTwo K hq
  simp only [evalOpenPath, evalOpenLetter, Matrix.mul_one] at hc
  have h := matOpNormLe_mellinOp_uncond hq 2 0
  simp only [openPathNormTrace, evalOpenPath, evalOpenLetter,
    evalDetLetter, Matrix.mul_one, abs_div, abs_of_pos card_units_real_pos, ← Matrix.mul_assoc]
  rw [convolution_of_balanced hc] at h ⊢
  rw [show Equiv.swap (0 : Fin 3) 2 = permRx by decide]
  convert abs_trace_conv_Rr_conv_Rx_le hq h h using 1
  norm_num

theorem openWordCancellation_nextHarderWitnessPath :
    OpenWordCancellationOn (fun w => w = nextHarderWitnessPath) := by
  refine ⟨27, 1, by norm_num, le_rfl, ?_⟩
  rintro _ rfl K _ _ _ hq _
  simpa using abs_openPathNormTrace_nextHarderWitnessPath hq

local notation "χ" => fun t : K => (quadraticChar K t : ℝ)

private def vertex (c : K) (s : Kˣ) := (s.val + c) ^ 2 / (4 * s.val)

private def confSum (f : Kˣ → ℝ) (w : K) :=
  ∑ t : Kˣ, (quadraticChar K (w - t.val) : ℝ) * f t

private theorem confEnergy (hq : Fintype.card K % 4 = 1)
    (hf : Quartet.matOpNormLe (convMat f) M) :
    ∑ w, confSum f w ^ 2 ≤ q * M ^ 2 := by
  let A := (Spectral.projU K).submatrix some some
  have ha : Quartet.matOpNormLe A 1 :=
    Quartet.matOpNormLe_submatrix (matOpNormLe_projU hq) some (Option.some_injective K)
  have he (w : K) : confSum f w = Real.sqrt q * (A.mulVec (extZero f)) w := by
    simp only [Matrix.mulVec, dotProduct, A, Matrix.submatrix_apply, Spectral.projU,
      Matrix.smul_apply, smul_eq_mul, one_div, Spectral.projConfR_some_some hq, mul_sum]
    have h := sum_units_eq_sub (fun t : K =>
      Real.sqrt q * ((Real.sqrt q)⁻¹ * χ (w - t) * extZero f t))
    simp only [show extZero f 0 = 0 by simp [extZero], mul_zero, sub_zero, ext_unit] at h
    rw [← h]
    refine sum_congr rfl fun t _ => ?_
    field_simp
  have h := ha.2 (extZero f)
  simp only [dotProduct, ← sq, one_pow, one_mul] at h
  have hh := sum_units_eq_sub (fun t : K => extZero f t ^ 2)
  simp only [ext_unit, show extZero f 0 = 0 by simp [extZero], zero_pow (by decide : 2 ≠ 0),
    sub_zero] at hh
  simp only [he, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ q), ← mul_sum]
  exact mul_le_mul_of_nonneg_left (h.trans (hh ▸ sum_sq_le_of_matOpNormLe_convMat hf))
    (by positivity)

private theorem vertexEnergy (hq : Fintype.card K % 4 = 1) (c : K)
    (hf : Quartet.matOpNormLe (convMat f) M) :
    ∑ s, confSum f (vertex c s) ^ 2 ≤ 2 * (q * M ^ 2) := by
  have h₂ := Ring.two_ne_zero (Basic.ringChar_ne_two_of_card_mod_four hq)
  have h₄ : (4 : K) ≠ 0 := by rw [show (4 : K) = 2 * 2 by ring]; exact mul_ne_zero h₂ h₂
  rw [← sum_fiberwise univ (vertex c)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (confEnergy hq hf) (by norm_num))
  rw [mul_sum]
  refine sum_le_sum fun w _ => ?_
  let S := univ.filter fun s : Kˣ => vertex c s = w
  have hc : S.card ≤ 2 := by
    by_cases h : S.Nonempty
    · obtain ⟨s, hs⟩ := h
      have hsub : S.image Units.val ⊆ {s.val, c ^ 2 / s.val} := by
        intro t ht
        obtain ⟨u, hu, rfl⟩ := mem_image.mp ht
        have e := (mem_filter.mp hu).2.trans (mem_filter.mp hs).2.symm
        unfold vertex at e
        have hu' := u.ne_zero
        have hs' := s.ne_zero
        field_simp at e
        have hz : (u.val - s.val) * (u.val * s.val - c ^ 2) = 0 := by
          linear_combination e
        simpa [eq_div_iff hs', sub_eq_zero] using mul_eq_zero.mp hz
      rw [← card_image_of_injective S Units.val_injective]
      exact (card_le_card hsub).trans (card_le_two)
    simp [not_nonempty_iff_eq_empty.mp h]
  calc
    _ = ∑ _s ∈ S, confSum f w ^ 2 := sum_congr rfl fun s hs => by rw [(mem_filter.mp hs).2]
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (sq_nonneg _)

private theorem parabola (hq : Fintype.card K % 4 = 1) (c : K) (s : Kˣ) (f : Kˣ → ℝ) :
    ∑ y : K, extZero f (y * (c + s.val * (1 - y))) =
      (∑ t, f t) + (quadraticChar K s.val : ℝ) * confSum f (vertex c s) := by
  have hk := Basic.ringChar_ne_two_of_card_mod_four hq
  have h₂ := Ring.two_ne_zero hk
  have hs := s.ne_zero
  let w := vertex c s
  let H := fun t : K => extZero f (w - s.val * t)
  have he (y : K) : extZero f (y * (c + s.val * (1 - y))) =
      H ((y - (s.val + c) / (2 * s.val)) ^ 2) := by
    unfold H w vertex
    congr 1
    rw [show (4 : K) = 2 * 2 by ring]
    field_simp
    ring
  simp_rw [he]
  refine (Equiv.sum_comp (Equiv.subRight ((s.val + c) / (2 * s.val)))
    (fun t => H (t ^ 2))).trans ?_
  have h : ∑ y, H (y ^ 2) = ∑ t : K, ((quadraticChar K t : ℝ) + 1) * H t := by
    apply Complex.ofReal_injective
    simpa using squares hk (fun t => (H t : ℂ))
  rw [h]
  let T := fun t : K => extZero f t + (quadraticChar K s.val : ℝ) *
    ((quadraticChar K (w - t) : ℝ) * extZero f t)
  have ht := sum_units_eq_sub T
  rw [show T 0 = 0 by simp [T, extZero], sub_zero] at ht
  refine Eq.trans (b := ∑ t, T t) ?_ ?_
  · refine Fintype.sum_equiv ((Equiv.mulLeft₀ s.val hs).trans (Equiv.subLeft w)) _ _
      fun t => ?_
    simp only [Equiv.trans_apply, Equiv.subLeft_apply, Equiv.mulLeft₀_apply, T, H,
      sub_sub_cancel, map_mul, Int.cast_mul]
    have hh : (quadraticChar K s.val : ℝ) ^ 2 = 1 := by exact_mod_cast quadraticChar_sq_one hs
    linear_combination -(quadraticChar K t : ℝ) * extZero f (w - s.val * t) * hh
  · rw [← ht]
    simp only [T, ext_unit, sum_add_distrib, ← mul_sum, confSum, w]

private def signed (r : Bool) (g : Kˣ → ℝ) (s : Kˣ) := g (if r then -s else s)

omit [Fintype K] in
private theorem signedExt (g : Kˣ → ℝ) (z : K) :
    extZero (signed true g) z = extZero g (-z) := by
  by_cases h : z = 0
  · simp [h, extZero]
  rw [extZero, extZero, dite_eq_left h, dite_eq_left (neg_ne_zero.mpr h)]
  change g (-Units.mk0 z h) = g _
  exact congrArg g (Units.ext rfl)

omit [DecidableEq K] [Fintype K] in
private theorem signedSum (r : Bool) (g : Kˣ → ℝ) (φ : ℝ → ℝ) [Fintype Kˣ] :
    ∑ s, φ (signed r g s) = ∑ s, φ (g s) := by
  cases r
  · rfl
  exact Equiv.sum_comp (Equiv.neg Kˣ) (fun s => φ (g s))

/-- Use the variable change z = c + s(1 - y). The reflected second endpoint
requires negating the argument of the second kernel. The subtracted term
removes y = 1. -/
private theorem traceParabola (hq : Fintype.card K % 4 = 1) (r : Bool) (f g : Kˣ → ℝ) :
    (convMat f * (Row5ArbitraryDegreeMobiusClosurePush.block g r * J)).trace =
      ∑ s : Kˣ, ((∑ t, f t) + (quadraticChar K s.val : ℝ) *
        confSum f (vertex (if r then 1 else 0) s) - extZero f (if r then 1 else 0)) *
        signed r g s := by
  let c : K := if r then 1 else 0
  let F := fun y z : K => extZero f (y * z) * extZero (signed r g) ((z - c) / (1 - y))
  have he (x y : Kˣ) : convMat f x y *
      (Row5ArbitraryDegreeMobiusClosurePush.block g r * J) y x = F y (x⁻¹ : Kˣ) := by
    rw [mul_permRj_apply]
    have e := entry g r (y * x) x⁻¹
    rw [mul_inv_cancel_right, Units.val_mul, Units.val_inv_eq_inv_val,
       mul_inv_cancel_right₀ x.ne_zero] at e
    rw [e]
    unfold F
    rw [← Units.val_inv_eq_inv_val]
    rw [← Units.val_mul, ext_unit]
    cases r <;> simp only [c, Bool.false_eq_true, ↓reduceIte, sub_zero,
      signedExt, ← neg_div, neg_sub]
    all_goals rfl
  have hz (y : K) : F y 0 = 0 := by simp [F, extZero]
  have e (y : K) : ∑ z : K, F y z = ∑ s : Kˣ,
      (extZero f (y * (c + s.val * (1 - y))) - if y = 1 then extZero f c else 0) *
        signed r g s := by
    by_cases hy : y = 1
    · simp [hy, F, extZero]
    let H := fun s : K => extZero f (y * (c + s * (1 - y))) * extZero (signed r g) s
    have h := sum_units_eq_sub H
    rw [show H 0 = 0 by simp [H, extZero], sub_zero] at h
    refine Eq.trans (b := ∑ s, H s) ?_ (by rw [← h]; simp [H, hy, ext_unit])
    symm
    have h1 : 1 - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy)
    refine Fintype.sum_equiv ((Equiv.mulRight₀ (1 - y) h1).trans (Equiv.addLeft c)) _ _
      fun s => ?_
    simp [H, F, mul_div_cancel_right₀ _ h1]
  rw [Matrix.trace]
  simp only [Matrix.diag_apply]
  have step (x : Kˣ) : (convMat f * (Row5ArbitraryDegreeMobiusClosurePush.block g r * J)) x x =
      ∑ y : Kˣ, F y (x⁻¹ : Kˣ) := by rw [Matrix.mul_apply]; simp_rw [he]
  simp_rw [step]
  rw [sum_comm]
  have ez (y : Kˣ) : ∑ x : Kˣ, F y (x⁻¹ : Kˣ) = ∑ z : K, F y z := by
    refine (Equiv.sum_comp (Equiv.inv Kˣ) (fun x => F y x)).trans ?_
    rw [sum_units_eq_sub, hz, sub_zero]
  simp_rw [ez, e]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [← sum_mul]
  let T := fun y : K => extZero f (y * (c + s.val * (1 - y))) -
    if y = 1 then extZero f c else 0
  have h := sum_units_eq_sub T
  rw [show T 0 = 0 by simp [T, extZero], sub_zero] at h
  rw [h]
  simp [T, sum_sub_distrib, parabola hq, c]

private theorem parabolicBound (hq : Fintype.card K % 4 = 1) (r : Bool)
    (hf : Quartet.matOpNormLe (convMat f) M) (hg : Quartet.matOpNormLe (convMat g) L) :
    |(convMat f * (Row5ArbitraryDegreeMobiusClosurePush.block g r * J)).trace| / N ≤
      4 * M * L / Real.sqrt q := by
  let c : K := if r then 1 else 0
  let T := fun s : Kˣ => (quadraticChar K s.val : ℝ) * confSum f (vertex c s)
  have hm := hf.1
  have hl := hg.1
  have hs : ∑ s, T s ^ 2 ≤ 2 * (q * M ^ 2) := by
    refine le_trans (le_of_eq ?_) (vertexEnergy hq c hf)
    refine sum_congr rfl fun s _ => ?_
    have h : (quadraticChar K s.val : ℝ) ^ 2 = 1 := by exact_mod_cast quadraticChar_sq_one s.ne_zero
    simp only [T, mul_pow, h, one_mul]
  have ht : |∑ s, T s * signed r g s| ≤ 2 * Real.sqrt q * M * L := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    refine (sum_mul_sq_le_sq_mul_sq univ T (signed r g)).trans ((mul_le_mul hs
      ((signedSum r g (fun t => t ^ 2)).le.trans (sum_sq_le_of_matOpNormLe_convMat hg))
        (by positivity) (by positivity)).trans ?_)
    simp only [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ q)]
    nlinarith [show 0 ≤ q * M ^ 2 * L ^ 2 by positivity]
  have hb : |extZero f c| ≤ M := by
    unfold extZero
    split
    · apply le_of_sq_le_sq _ hm
      rw [sq_abs]
      exact (single_le_sum (f := fun u => f u ^ 2) (fun _ _ => sq_nonneg _)
        (mem_univ _)).trans (sum_sq_le_of_matOpNormLe_convMat hf)
    simpa using hm
  have hk : |((∑ t, f t) - extZero f c) * ∑ s, signed r g s| ≤ (M + M) * L := by
    rw [abs_mul, signedSum r g (fun t => t)]
    exact mul_le_mul ((abs_sub ..).trans (add_le_add
      (abs_sum_le_of_matOpNormLe_convMat hf) hb)) (abs_sum_le_of_matOpNormLe_convMat hg)
        (by positivity) (by positivity)
  rw [traceParabola hq]
  change |∑ s, ((∑ t, f t) + T s - extZero f c) * signed r g s| / N ≤ _
  simp_rw [add_sub_right_comm, add_mul, sum_add_distrib, ← mul_sum]
  have hr : 2 ≤ Real.sqrt q := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    linarith [five_le_card hq]
  refine (div_le_div_of_nonneg_right ((abs_add_le ..).trans (add_le_add hk ht))
    card_units_real_pos.le).trans ?_
  rw [card_units_real hq]
  calc
    _ ≤ 3 * M * L * (Real.sqrt q / (q - 1)) := by
      rw [← mul_div_assoc]
      have he := mul_le_mul_of_nonneg_right hr (mul_nonneg hm hl)
      exact div_le_div_of_nonneg_right (by nlinarith) (by linarith [five_le_card hq])
    _ ≤ 3 * M * L * ((5 / 4) / Real.sqrt q) :=
      mul_le_mul_of_nonneg_left (sqrt_div_card_sub_one_le hq) (by positivity)
    _ ≤ _ := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by nlinarith [mul_nonneg hm hl]) (by positivity)

theorem abs_trace_conv_Rr_conv_J_le (hq : Fintype.card K % 4 = 1)
    (hf : Quartet.matOpNormLe (convMat f) M) (hg : Quartet.matOpNormLe (convMat g) L) :
    |(convMat f * R * convMat g * J).trace| / N ≤ 4 * M * L / Real.sqrt q := by
  simpa only [Row5ArbitraryDegreeMobiusClosurePush.block, Bool.false_eq_true, ite_false,
    Matrix.mul_one, Matrix.mul_assoc] using parabolicBound hq false hf hg

theorem abs_trace_conv_Rr_conv_Rr_J_le (hq : Fintype.card K % 4 = 1)
    (hf : Quartet.matOpNormLe (convMat f) M) (hg : Quartet.matOpNormLe (convMat g) L) :
    |(convMat f * R * convMat g * R * J).trace| / N ≤ 4 * M * L / Real.sqrt q := by
  simpa only [Row5ArbitraryDegreeMobiusClosurePush.block, ite_true, Matrix.mul_assoc]
    using parabolicBound hq true hf hg

private def Good (K : Type) [Field K] [Fintype K] [DecidableEq K]
    (π σ : Equiv.Perm (Fin 3)) : Prop :=
  ∀ (f g : Kˣ → ℝ) (M L : ℝ), Quartet.matOpNormLe (convMat f) M →
    Quartet.matOpNormLe (convMat g) L →
    |(convMat f * permTorusMat K π * (convMat g * permTorusMat K σ)).trace| /
      (Fintype.card Kˣ : ℝ) ≤ 4 * M * L / Real.sqrt (Fintype.card K)

variable {π σ : Equiv.Perm (Fin 3)}

private theorem Good.swap (h : Good K π σ) : Good K σ π := by
  intro f g M L hf hg
  rw [Matrix.trace_mul_comm, mul_right_comm 4 M L]
  exact h _ _ _ _ hg hf

private theorem Good.right (h : Good K π σ) : Good K (π * permRj) (permRj * σ) := by
  intro f g M L hf hg
  have ht := matOpNormLe_transpose hg
  rw [Row5ArbitraryDegreeMobiusClosurePush.trans] at ht
  have e := h _ _ _ _ hf ht
  rw [← Row5ArbitraryDegreeMobiusClosurePush.trans, ← flipConv] at e
  simpa only [perm_j, j_perm, Matrix.mul_assoc] using e

private theorem Good.left (h : Good K π σ) : Good K (permRj * π) (σ * permRj) :=
  h.swap.right.swap

private theorem Good.orbit (h : Good K π σ) {ρ τ : Equiv.Perm (Fin 3)}
    (he : (ρ = π ∧ τ = σ) ∨ (ρ = π * permRj ∧ τ = permRj * σ) ∨
      (ρ = permRj * π ∧ τ = σ * permRj) ∨
      (ρ = permRj * (π * permRj) ∧ τ = permRj * σ * permRj)) : Good K ρ τ := by
  rcases he with e | e | e | e <;> obtain ⟨rfl, rfl⟩ := e
  · exact h
  · exact h.right
  · exact h.left
  · exact h.right.left

set_option maxHeartbeats 2000000 in
-- The two permutation case splits generate 36 goals.
private theorem goodAll (hq : Fintype.card K % 4 = 1)
    (hm : Moving π ∨ Moving σ) (hne : π * σ ≠ 1) : Good K π σ := by
  have a : Good K permRr 1 := by
    intro f g M L hf hg
    have h := diagSum_energy_degFreeMobius hq hg (π := permRr) (σ := 1) (.inl ⟨rfl, rfl⟩)
    have hc : Cov false false (convMat f) := by
      intro x y u
      simp only [convMat, scale, twist, Matrix.of_apply, Bool.false_eq_true, ite_false, one_mul]
      congr 1
      rw [mul_inv, mul_mul_mul_comm, mul_inv_cancel, one_mul]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (permTorusMat K permRr)]
    exact traceBound hq hc hf hg.1 (by simpa only [Bound, mul_pow, show (3 : ℝ) ^ 2 = 9 by norm_num]
      using h)
  have b : Good K permRr permRj := by
    intro f g M L hf hg
    simpa only [Matrix.mul_assoc] using abs_trace_conv_Rr_conv_J_le hq hf hg
  have c : Good K permRr (permRr * permRj) := by
    intro f g M L hf hg
    simpa only [perm_j, Matrix.mul_assoc] using abs_trace_conv_Rr_conv_Rr_J_le hq hf hg
  have d : Good K permRr permRx := by
    intro f g M L hf hg
    rw [← Matrix.mul_assoc]
    exact (abs_trace_conv_Rr_conv_Rx_le hq hf hg).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hf.1) hg.1)
      (by positivity))
  rcases perm_cases π with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases perm_cases σ with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | exact (hne (by decide)).elim
    | exact (absurd hm (by unfold Moving; decide))
    | exact a.orbit (by decide)
    | exact a.swap.orbit (by decide)
    | exact b.orbit (by decide)
    | exact b.swap.orbit (by decide)
    | exact c.orbit (by decide)
    | exact c.swap.orbit (by decide)
    | exact d.orbit (by decide)

/-- An inverse pair needs the normalized trace of the second straightened block.
For every other moving pair the error parameter can be set to zero. -/
theorem abs_trace_two_perm_arbitrary_conv (hq : Fintype.card K % 4 = 1)
    {A B : Matrix Kˣ Kˣ ℝ} {i j : Bool} {C : ℝ}
    (ha : Cov i false A) (hop : Quartet.matOpNormLe A M)
    (hb : Cov j false B) (hn : Quartet.matOpNormLe B L)
    (hm : Moving π ∨ Moving σ) (hc : 0 ≤ C)
    (ht : absorb i π * absorb j σ = 1 →
      |(straighten j B).trace / N| ≤ C / Real.sqrt q) :
    |(A * permTorusMat K π * (B * permTorusMat K σ)).trace| / N ≤
      4 * M * (L + C) / Real.sqrt q := by
  have hmov : Moving (absorb i π) ∨ Moving (absorb j σ) := by
    have h (k : Bool) (τ : Equiv.Perm (Fin 3)) : Moving τ → Moving (absorb k τ) := by
      revert k τ
      unfold Moving Row5ArbitraryDegreeMobiusClosurePush.absorb
      decide
    exact hm.imp (h i π) (h j σ)
  by_cases e : absorb i π * absorb j σ = 1
  · have h : Moving (absorb i π) := by
      rcases hmov with h | h
      · exact h
      rw [eq_inv_of_mul_eq_one_left e]
      exact ⟨by simpa using h.1, fun he =>
        h.2 (by rw [← inv_inv (absorb j σ), he, show permRj⁻¹ = permRj by decide])⟩
    exact abs_trace_inverseMoving hq ha hop hb hn ⟨h, e⟩ (ht e)
  obtain ⟨xa, ya⟩ := straight hq ha hop
  obtain ⟨xb, yb⟩ := straight hq hb hn
  rw [absorb_eq i, absorb_eq j B]
  rw [convolution_of_balanced xa] at ya ⊢
  rw [convolution_of_balanced xb] at yb ⊢
  exact (goodAll hq hmov e _ _ _ _ ya yb).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hc)
      (mul_nonneg (by norm_num) hop.1)) (by positivity))

/-- All 28 non-inverse cases after the two inversion parities have been absorbed. -/
theorem abs_trace_two_perm_noninverse (hq : Fintype.card K % 4 = 1)
    {A B : Matrix Kˣ Kˣ ℝ} {i j : Bool}
    (ha : Cov i false A) (hop : Quartet.matOpNormLe A M)
    (hb : Cov j false B) (hn : Quartet.matOpNormLe B L)
    (hm : Moving π ∨ Moving σ) (he : absorb i π * absorb j σ ≠ 1) :
    |(A * permTorusMat K π * (B * permTorusMat K σ)).trace| / N ≤
      4 * M * L / Real.sqrt q := by
  simpa using abs_trace_two_perm_arbitrary_conv hq ha hop hb hn hm (le_refl 0)
    (fun h => (he h).elim)

end Fourier

open Row5MaskedMobiusBlocksClosurePush

/-- Once inversions have been absorbed, the inverse cases use the same
positive singleton hypothesis as the earlier Möbius reduction. -/
def IsAllTwoPermArbitraryConvCutPath := RotClosure fun w =>
  ∃ (p r : OpenPath) (i j : Bool) (π σ : Option (Equiv.Perm (Fin 3))),
    w = p ++ flank π ++ (r ++ flank σ) ∧
    Row5ArbitraryDegreeMobiusClosurePush.Balanced i p ∧
    Row5ArbitraryDegreeMobiusClosurePush.Balanced j r ∧
    (Moving (π.getD 1) ∨ Moving (σ.getD 1)) ∧
    (absorb i (π.getD 1) * absorb j (σ.getD 1) = 1 → PositiveSingleton r)

def IsPostWave59ResidualMellinOnlyPath (w : OpenPath) : Prop :=
  IsPostWave58KResidualMellinOnlyPath w ∧ ¬ IsAllTwoPermArbitraryConvCutPath w

theorem nextHarderWitnessPath_removed :
    ¬ IsPostWave59ResidualMellinOnlyPath nextHarderWitnessPath := by
  intro h
  exact h.2 (RotClosure.self ⟨[.mellin 2 0], [.mellin 2 0], false, false, some permRr,
    some (Equiv.swap 0 2), rfl, balTwo, balTwo, .inl ⟨by decide, by decide⟩,
    fun _ => ⟨2, 0, by decide, rfl⟩⟩)

section Singleton

open MellinMultConv LegendreSymPower

private theorem pell (n : ℕ) : pellWeight n ≤ 5 ^ n ∧ pellDegree n ≤ 5 ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n h k =>
    rw [pellWeight, pellDegree, pow_succ]
    rw [pow_succ] at k ⊢
    constructor <;> omega

theorem abs_openPathNormTrace_positive_mellin (hq : Fintype.card K % 4 = 1) (a b : ℕ)
    (hp : 0 < a + b) :
    |openPathNormTrace K hq [.mellin a b]| ≤ 10000 * 5 ^ (a + b) / Real.sqrt (Fintype.card K) := by
  by_cases h : a + b ≤ 2
  · refine (abs_openPathNormTrace_mellin_le hq a b (by omega) h).trans ?_
    apply div_le_div_of_nonneg_right _ (by positivity)
    have ha : a ≤ 2 := by omega
    have hb : b ≤ 2 := by omega
    interval_cases a <;> interval_cases b <;> norm_num [marginalCost]
  have : Fact (ringChar K ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hq⟩
  obtain ⟨ι⟩ := PadicAlgCl.nonempty_ringHom_complex 2
  have he := abs_openPathNormTrace_sub_marginal_le ι hq [] [] a b
    (by change ∀ d ∈ ([] : List (Fin 4)), _; simp) rfl rfl
  change |openPathNormTrace K hq [.mellin a b] - (sumTrace ι (marginalTerms K ι a b 0) 1).re| ≤
    _ * (22 * ((0 : ℕ) : ℝ) ^ 2) / _ at he
  simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, zero_div, abs_nonpos_iff, sub_eq_zero] at he
  rw [he]
  refine (Complex.abs_re_le_norm _).trans ((norm_marginal_le_betti_of_lt_one ι a b 0
    (marginalSpectrum_lt_one_unconditional ι hq a b 0 (by omega))).trans
    (div_le_div_of_nonneg_right ((marginalSpectrum_totalVariation_le ι hq a b 0).trans ?_)
      (by positivity)))
  suffices marginalBettiBound a b 0 ≤ 10000 * 5 ^ (a + b) by exact_mod_cast this
  simp only [marginalBettiBound, Int.natAbs_zero, zero_add, mul_one, pow_add]
  have h1 := Nat.mul_le_mul (pell a).1 (pell b).1
  have h2 := Nat.mul_le_mul (pell a).2 (pell b).1
  have h3 := Nat.mul_le_mul (pell a).1 (pell b).2
  omega

private theorem positiveBound : OpenWordCancellationOn PositiveSingleton := by
  refine ⟨10000, 5, by norm_num, by norm_num, ?_⟩
  rintro _ ⟨a, b, hp, rfl⟩ K _ _ _ hq _
  refine (abs_openPathNormTrace_positive_mellin hq a b hp).trans ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply pow_le_pow_right₀ (by norm_num)
  simp only [wordComplexity_cons, wordComplexity_nil, OpenLetter.complexity]
  split_ifs <;> omega

private theorem invSingletonBound :
    OpenWordCancellationOn (fun w => ∃ j r, PositiveSingleton r ∧ w = withInv j r) := by
  apply (openWordCancellationOn_or positiveBound
    (elementary_bound.openWordCancellationOn (by norm_num))).mono
  rintro _ ⟨j, _, ⟨a, b, hab, rfl⟩, rfl⟩
  cases j
  · exact .inl ⟨a, b, hab, rfl⟩
  refine .inr (.inl ⟨(a, b), [.perm permRj], by simp [IsMaskPermList], ?_, ?_⟩)
  · simp [gapPerm, show permRj ≠ 1 by decide]
  have hn : (a, b) ≠ (0, 0) := by simp; omega
  simp [withInv, merged, hn, letter]

end Singleton

theorem openWordCancellationOn_allTwoPermArbitraryConvCut :
    OpenWordCancellationOn IsAllTwoPermArbitraryConvCutPath := by
  obtain ⟨C, D, hC, hD, h⟩ := invSingletonBound
  let E := max 64 D
  have he : 1 ≤ E := hD.trans (le_max_right _ _)
  have hd : 0 < D := by linarith
  apply openWordCancellationOn_rotClosure
  refine ⟨4 * (1 + C * D), E, by positivity, he, ?_⟩
  rintro w ⟨p, r, i, j, π, σ, rfl, hp, hr, mov, pair⟩ K _ _ _ hq hk
  have ev (τ : Option (Equiv.Perm (Fin 3))) :
      evalOpenPath K hq (flank τ) = permTorusMat K (τ.getD 1) := by
    cases τ <;> simp [flank, evalOpenPath, evalOpenLetter, evalDetLetter,
      Row5PunctureAndRuleCombinatorics.permTorusMat_one]
  rw [openPathNormTrace, abs_div, abs_of_pos card_units_real_pos, evalOpenPath_append,
    evalOpenPath_append, evalOpenPath_append, ev, ev]
  refine (abs_trace_two_perm_arbitrary_conv hq (hp K hq) (matOpNormLe_evalOpenPath_uncond hq p)
    (hr K hq) (matOpNormLe_evalOpenPath_uncond hq r)
    (C := C * D * E ^ wordComplexity r) mov (by positivity) ?_).trans ?_
  · intro heq
    have b := pair heq
    have e : straighten j (evalOpenPath K hq r) = evalOpenPath K hq (withInv j r) := by
      cases j <;> simp [withInv, straighten, evalOpenPath_append, evalOpenPath,
        evalOpenLetter, evalDetLetter]
    rw [e]
    refine (h _ ⟨j, r, b, rfl⟩ K hq hk).trans (div_le_div_of_nonneg_right ?_ (by positivity))
    rw [mul_assoc C D]
    apply mul_le_mul_of_nonneg_left _ hC.le
    calc
      _ ≤ D ^ (wordComplexity r + 1) := by
        apply pow_le_pow_right₀ hD
        cases j <;> simp [withInv, wordComplexity_append, wordComplexity_cons,
          wordComplexity_nil, OpenLetter.complexity]
      _ ≤ _ := by
        rw [pow_succ', mul_le_mul_iff_right₀ hd]
        exact pow_le_pow_left₀ hd.le (le_max_right _ _) _
  apply div_le_div_of_nonneg_right _ (by positivity)
  have aux (v : OpenPath) : openPathNormBound v ≤ E ^ wordComplexity v :=
    (openPathNormBound_le v).2.trans (pow_le_pow_left₀ (by norm_num) (le_max_left _ _) _)
  have ep := (openPathNormBound_le p).1
  have er := (openPathNormBound_le r).1
  calc
    _ ≤ 4 * E ^ wordComplexity p * (E ^ wordComplexity r + C * D * E ^ wordComplexity r) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (aux p) (by norm_num))
        (add_le_add_left (aux r) _) (by positivity) (by positivity)
    _ = 4 * (1 + C * D) * E ^ (wordComplexity p + wordComplexity r) := by rw [pow_add]; ring
    _ ≤ _ := by
      simp only [wordComplexity_append]
      apply mul_le_mul_of_nonneg_left (pow_le_pow_right₀ he _) (by positivity)
      omega

theorem cliqueBound_c68634297_of_marginal_and_postWave59Residual
    (hmarg : Mellin.MellinMarginalStmt)
    (hres : OpenWordCancellationOn IsPostWave59ResidualMellinOnlyPath) :
    paleyCliqueConst ≤ ((Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) : ℝ) : EReal) ∧
      Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) < (68634297 / 100000000 : ℝ) := by
  apply cliqueBound_c68634297_of_marginal_and_postWave58KResidual hmarg
  refine (openWordCancellationOn_or openWordCancellationOn_allTwoPermArbitraryConvCut
    hres).mono fun w hw => ?_
  by_cases h : IsAllTwoPermArbitraryConvCutPath w
  · exact .inl h
  exact .inr ⟨hw, h⟩

theorem cliqueBound_c68634297_of_marginal_and_postWave59Residual_decimal
    (hmarg : Mellin.MellinMarginalStmt)
    (hres : OpenWordCancellationOn IsPostWave59ResidualMellinOnlyPath) :
    paleyCliqueConst ≤ ((Real.sqrt (4 * (0.35330 : ℝ) / 3) : ℝ) : EReal) ∧
      Real.sqrt (4 * (0.35330 : ℝ) / 3) < 0.68634297 :=
  frozen_decimal_iff.mpr
    (cliqueBound_c68634297_of_marginal_and_postWave59Residual hmarg hres)

section Witness

open Row5EvenInversionAndPureCovariantClosure (net net_square)

private abbrev cycleP := permRr * permRj
private abbrev mm := OpenLetter.mellin 2 0
private abbrev pp (π : Equiv.Perm (Fin 3)) := OpenLetter.det (.perm π)

abbrev postWave59WitnessPath : OpenPath :=
  [.mellin 2 0, .det (.perm permRr), .mellin 2 0, .det (.perm permRr),
    .mellin 2 0, .det (.perm (permRr * permRj))]

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Scale the degree-one convolution by five so the covariance tests use integers. -/
private def integ (x y : (ZMod 5)ˣ) : ℤ :=
  let t := ((y * x⁻¹ : (ZMod 5)ˣ) : ZMod 5)
  quadraticChar (ZMod 5) (1 - t) * LegendreSecondMoment.legendreTraceSum (ZMod 5) t

private def small (x y : (ZMod 5)ˣ) : ℤ :=
  (∑ z, integ x z * integ z y) - if x = y then 25 else 0

private theorem value (x y : (ZMod 5)ˣ) : T x y = (small x y : ℝ) / 25 := by
  have h (u v : (ZMod 5)ˣ) : convMat legendreKer u v = (integ u v : ℝ) / 5 := by
    simp only [convMat, Matrix.of_apply, legendreKer, ZMod.card, integ, Int.cast_mul]
    push_cast
    ring
  rw [T, mellinOp_two_zero, mellinOp_one_zero_eq, Matrix.sub_apply, Matrix.one_apply,
    Matrix.mul_apply]
  simp only [h, small, Int.cast_sub, Int.cast_sum, Int.cast_mul, Int.cast_ite,
    Int.cast_ofNat, Int.cast_zero, sub_div, sum_div, div_mul_div_comm]
  norm_num
  split <;> ring

local notation "U" => (ZMod 5)ˣ

private def tab (x y : U) : ℤ :=
  if x = y then -13 else if x.val = -y.val then 8 else -8

set_option maxHeartbeats 1200000 in
-- Evaluate all sixteen integer entries in the field of five elements.
private theorem smallTab : ∀ x y, small x y = tab x y := by decide

private def intRow (π : Equiv.Perm (Fin 3)) (x y : U) : ℤ :=
  if (if π = permRr then y.val else (y⁻¹ : U).val) = 1 - x.val then 1 else 0

private theorem rowVal {π : Equiv.Perm (Fin 3)} (h : π = permRr ∨ π = cycleP)
    (x y : U) : permTorusMat (ZMod 5) π x y = (intRow π x y : ℝ) := by
  rcases h with rfl | rfl
  · simp [intRow, AppendixASheaf.permTorusMat_permRr_apply]
  rw [cycleP, perm_j, mul_permRj_apply, AppendixASheaf.permTorusMat_permRr_apply]
  simp [intRow, -Units.val_inv_eq_inv_val, show permRr * permRj ≠ permRr by decide]

private def testVec (π : Equiv.Perm (Fin 3)) (x : U) : ℤ :=
  ∑ y, tab x y * (∑ z, intRow π y z * (21 + tab z 1))

set_option maxHeartbeats 1200000 in
-- Compare the two row sums after clearing denominators.
private theorem testVec_ne :
    testVec permRr two ≠ testVec permRr 1 ∧ testVec cycleP two ≠ testVec cycleP 1 := by
  decide

private theorem rowPair {π : Equiv.Perm (Fin 3)} (h : π = permRr ∨ π = cycleP)
    (x : U) : rows (T * (permTorusMat (ZMod 5) π * T)) x =
      (21 + (tab x 1 : ℝ)) * 21 / 625 := by
  have a (y : U) : rows (permTorusMat (ZMod 5) π * T) y =
      (if y = 1 then 0 else 1) * (-21 / 25) := by
    rw [prod]
    simp_rw [rowsT, ← sum_mul]
    congr 1
    rcases h with rfl | rfl
    · exact rowsR y
    rw [cycleP, perm_j]
    simp only [mul_permRj_apply]
    exact (Equiv.sum_comp (Equiv.inv U) _).trans (rowsR y)
  rw [prod]
  simp_rw [a, ← mul_assoc, ← sum_mul]
  have z (y : U) : T x y * (if y = 1 then 0 else 1) =
      T x y - (if y = 1 then T x y else 0) := by split <;> simp
  simp_rw [z, sum_sub_distrib, sum_ite_eq', ite_eq_left (mem_univ _)]
  rw [← rows, rowsT, value, smallTab]
  ring

private theorem rowTriple {π σ : Equiv.Perm (Fin 3)} (h : π = permRr ∨ π = cycleP)
    (k : σ = permRr ∨ σ = cycleP) (x : U) :
    rows (T * (permTorusMat (ZMod 5) π * (T * (permTorusMat (ZMod 5) σ * T)))) x =
      (testVec π x : ℝ) * 21 / 15625 := by
  rw [prod]
  simp only [prod, rowPair k, rowVal h, value, smallTab, testVec, Int.cast_sum,
    Int.cast_mul, Int.cast_add, Int.cast_ofNat, sum_mul, sum_div, mul_sum]
  refine sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
  ring

private theorem notBal {i : Bool} {w : OpenPath}
    (h : rows (evalOpenPath (ZMod 5) five w) two ≠ rows (evalOpenPath (ZMod 5) five w) 1) :
    ¬ Row5ArbitraryDegreeMobiusClosurePush.Balanced i w := by
  intro hc
  apply h
  refine Fintype.sum_equiv (Equiv.mulLeft (scale i two)).symm _ _ fun y => ?_
  simpa [twist] using hc (ZMod 5) five 1 ((Equiv.mulLeft (scale i two)).symm y) two

private theorem shortBad {π : Equiv.Perm (Fin 3)} (h : π = permRr ∨ π = cycleP)
    (i : Bool) : ¬ Row5ArbitraryDegreeMobiusClosurePush.Balanced i [mm, pp π, mm] := by
  apply notBal
  simp only [evalOpenPath, evalOpenLetter, evalDetLetter, Matrix.mul_one]
  rw [rowPair h, rowPair h, show tab two 1 = -8 by decide, show tab 1 1 = -13 by decide]
  norm_num

private theorem longBad {π σ : Equiv.Perm (Fin 3)} (h : π = permRr ∨ π = cycleP)
    (k : σ = permRr ∨ σ = cycleP) (i : Bool) :
    ¬ Row5ArbitraryDegreeMobiusClosurePush.Balanced i [mm, pp π, mm, pp σ, mm] := by
  apply notBal
  simp only [evalOpenPath, evalOpenLetter, evalDetLetter, Matrix.mul_one]
  rw [rowTriple h k, rowTriple h k]
  have e : testVec π two ≠ testVec π 1 := by
    rcases h with rfl | rfl
    · exact testVec_ne.1
    exact testVec_ne.2
  intro he
  exact e (Int.cast_injective (α := ℝ) (by linarith))

private theorem witnessRot {π : Equiv.Perm (Fin 3)} {w : OpenPath}
    (h : List.IsRotated postWave59WitnessPath (pp π :: w)) :
    ∃ σ τ, (σ = permRr ∨ σ = cycleP) ∧ (τ = permRr ∨ τ = cycleP) ∧
      w = [mm, pp σ, mm, pp τ, mm] := by
  rw [List.isRotated_iff_mem_map_range] at h
  obtain ⟨n, hn, e⟩ := List.mem_map.mp h
  have hn' : n < 7 := List.mem_range.mp hn
  interval_cases n <;> revert e <;>
    simp only [postWave59WitnessPath, pp, List.rotate_cons_succ, List.cons_append,
      List.nil_append, List.rotate_zero, List.cons.injEq, OpenLetter.det.injEq,
      DetLetter.perm.injEq, and_imp, reduceCtorEq, false_implies]
  · rintro rfl rfl
    exact ⟨permRr, cycleP, .inl rfl, .inr rfl, rfl⟩
  · rintro rfl rfl
    exact ⟨cycleP, permRr, .inr rfl, .inl rfl, rfl⟩
  · rintro rfl rfl
    exact ⟨permRr, permRr, .inl rfl, .inl rfl, rfl⟩

private theorem oneBad {π : Equiv.Perm (Fin 3)} {p r : OpenPath} {i j : Bool}
    (hp : Row5ArbitraryDegreeMobiusClosurePush.Balanced i p)
    (hr : Row5ArbitraryDegreeMobiusClosurePush.Balanced j r)
    (h : List.IsRotated postWave59WitnessPath (pp π :: (p ++ r))) : False := by
  obtain ⟨σ, τ, hs, ht, he⟩ := witnessRot h
  apply longBad hs ht (xor i j)
  rw [← he]
  intro K _ _ _ hq
  rw [evalOpenPath_append]
  exact (hp K hq).mul (hr K hq)

private theorem splitFive {p r : OpenPath} {π σ τ : Equiv.Perm (Fin 3)}
    (h : r ++ pp π :: p = [mm, pp σ, mm, pp τ, mm]) :
    r = [mm, pp σ, mm] ∨ p = [mm, pp τ, mm] := by
  rcases r with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨u, v⟩⟩⟩⟩⟩⟩ <;>
    revert h <;> simp [mm, pp]
  grind

private theorem noCut {π σ : Option (Equiv.Perm (Fin 3))} {p r : OpenPath} {i j : Bool}
    (hp : Row5ArbitraryDegreeMobiusClosurePush.Balanced i p)
    (hr : Row5ArbitraryDegreeMobiusClosurePush.Balanced j r)
    (rot : List.IsRotated postWave59WitnessPath (p ++ flank π ++ (r ++ flank σ))) :
    π = none ∧ σ = none := by
  cases π with
  | none =>
    cases σ with
    | none => exact ⟨rfl, rfl⟩
    | some σ =>
      simp only [flank, Option.toList_none, List.map_nil, List.append_nil] at rot
      rw [← List.append_assoc] at rot
      exact (oneBad (π := σ) hp hr (rot.trans List.isRotated_append)).elim
  | some π =>
    rw [List.append_assoc] at rot
    have h := rot.trans List.isRotated_append
    exfalso
    cases σ with
    | none =>
      apply oneBad (π := π) hr hp
      simpa [flank, pp] using h
    | some σ =>
      have a : List.IsRotated postWave59WitnessPath (pp π :: (r ++ pp σ :: p)) := by
        simpa [flank, pp] using h
      obtain ⟨ρ, τ, hs, ht, he⟩ := witnessRot a
      rcases splitFive he with rfl | rfl
      · exact shortBad hs j hr
      exact shortBad ht i hp

private theorem excludeSix {r : OpenPath} (hj : .det (.perm permRr) ∈ r)
    (hc : countMellin r ≠ 1) (hi : OpenLetter.mellin 2 0 ∈ r.tail.dropLast)
    (hm : ∃ s ∈ r.dropLast.dropLast, ¬ dilationLetter s)
    (h₁ : r.tail ∉ collapsingGaps) (h₂ : r.tail.dropLast ∉ collapsingGaps)
    (ht : openConfCount r.tail ≠ 1) (hd : openConfCount r.tail.dropLast ≠ 1)
    (hl : r.length = 6) : Excluded r := by
  obtain ⟨s, hs, hn⟩ := hm
  refine excluded_of_core (not_closed_marginal_of hj (not_singleGapShape_of_countMellin hc)
    (not_singleGapShape_of_countMellin hc) (not_dilationPermShape_of_mem hn hs) ?_ ?_)
    h₁ h₂ (.inr ht) (.inl (.inr hd))
  · rintro ⟨a, b, c, d, g, _, _, rfl⟩
    simp at hi
  · rintro ⟨a, b, c, d, e, rfl⟩
    simp at hl

private theorem postWave59WitnessPath_prior :
    IsMellinOnlyPath postWave59WitnessPath ∧ AdmissibleOpenPath postWave59WitnessPath ∧
      IsPostWave55ResidualMellinOnlyPath postWave59WitnessPath := by
  have hm : IsMellinOnlyPath postWave59WitnessPath := fun s hs d h => by subst h; simp at hs
  have ha : AdmissibleOpenPath postWave59WitnessPath := by
    refine ⟨⟨_, List.mem_cons_self, rfl⟩, ?_⟩
    simp only [AdmissibleFrom, isOutsidePairStabGap, inPairStabGap, List.nil_append]
    decide
  have hx : ∀ x y : OpenPath, postWave59WitnessPath = x ++ y → Excluded (y ++ x) := by
    intro x y e
    by_contra hn
    rcases rotClosure_six (P := fun r => ¬ Excluded r) ⟨x, y, e, hn⟩ with
       h | h | h | h | h | h <;>
      apply h <;> refine excludeSix (by simp) (by decide) (by simp) ?_
        (by simp [collapsingGaps, witnessGap, gapPath])
        (by simp [collapsingGaps, witnessGap, gapPath]) (by decide) (by decide) rfl <;>
      simp [dilationLetter]
  have hn : net postWave59WitnessPath ^ 2 ≠ 1 := by decide
  refine ⟨hm, ha, ⟨isPostSingleUResidual_of hm ha (.inr (by decide)) hx, ?_⟩, ?_⟩
  · intro h
    rcases rotClosure_six h with h | h | h | h | h | h <;>
      exact not_twoUCollapseShape_of_blocks (by decide) h
  rintro (hs | h | h | h | hs)
  · rcases rotClosure_six hs with h | h | h | h | h | h <;>
      exact (Row5TwoPermMellinClosurePush.interior (by simp)).1 h
  · exact hn (net_square (.inl h))
  · exact hn (net_square (.inr h))
  · have h' := h.1.1 (.det (.perm permRr)) (by simp)
    exact absurd h' (by change ¬ (permRr = 1 ∨ permRr = permRj); decide)
  · rcases rotClosure_six hs with h | h | h | h | h | h <;>
      exact (Row5TwoPermMellinClosurePush.interior (by simp)).2 h

private theorem noSlideSix {x y : OpenPath} (e : postWave59WitnessPath = x ++ y)
    {s : OpenLetter} (hs : s ∈ y ++ x) : ¬ SlideLetter s := by
  have hm : s ∈ postWave59WitnessPath := by
    rw [e, List.mem_append, or_comm]
    exact List.mem_append.mp hs
  simp only [postWave59WitnessPath, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [SlideLetter, BridgeLetter, show permRr ≠ permRj by decide,
      show permRr ≠ 1 by decide, show permRr * permRj ≠ permRj by decide,
      show permRr * permRj ≠ 1 by decide]

private theorem postWave59WitnessPath_postWave58 :
    IsMellinOnlyPath postWave59WitnessPath ∧ AdmissibleOpenPath postWave59WitnessPath ∧
      IsPostWave58ResidualMellinOnlyPath postWave59WitnessPath := by
  obtain ⟨hm, ha, hr⟩ := postWave59WitnessPath_prior
  refine ⟨hm, ha, ⟨⟨hr, ?_⟩, ?_, ?_⟩, ?_⟩
  · rintro ⟨x, y, e, h⟩
    obtain ⟨p, s, v, he, hs⟩ := first_two h
    exact noSlideSix e (by rw [he]; simp : s ∈ y ++ x) (.inr hs)
  · rintro ⟨x, y, e, p, i, rev, b, he, _⟩
    have hd : OpenLetter.det (.mask false true) ∈ postWave59WitnessPath := by
      rw [e, List.mem_append, or_comm, ← List.mem_append, he]
      cases rev <;> simp [tailBlock]
    simp [postWave59WitnessPath] at hd
  · rintro ⟨x, y, e, p, r, g, u, he, hn, hg, _⟩
    obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil g hn
    exact noSlideSix e (by rw [he]; simp [hs] : s ∈ y ++ x) (hg s hs)
  · rintro ⟨x, y, e, p, i, b, π, σ, he, _⟩
    have hd : letter (axis b) ∈ postWave59WitnessPath := by
      rw [e, List.mem_append, or_comm, ← List.mem_append, he]
      simp [cut]
    cases b <;> simp [postWave59WitnessPath, letter, axis] at hd

theorem postWave59WitnessPath_survives :
    IsMellinOnlyPath postWave59WitnessPath ∧ AdmissibleOpenPath postWave59WitnessPath ∧
      IsPostWave59ResidualMellinOnlyPath postWave59WitnessPath := by
  obtain ⟨hm, ha, hw⟩ := postWave59WitnessPath_postWave58
  refine ⟨hm, ha, ⟨⟨hw, ?_⟩, ?_⟩, ?_⟩
  · rintro ⟨x, y, e, p, r, i, j, π, σ, eq, hp, hr, h⟩
    obtain ⟨rfl, rfl⟩ := noCut (π := π) (σ := σ) hp hr (by
      rw [e, ← eq]
      exact List.isRotated_append)
    have hh := h.imp_right And.left
    cases i <;> cases j <;> revert hh <;>
      unfold IsDegFreeMobiusPair IsInverseMovingPair Moving <;> decide
  · rintro ⟨x, y, e, p, i, π, σ, a, l, b, c, f, he, _⟩
    have hd : letter (axis b) ∈ postWave59WitnessPath := by
      rw [e, List.mem_append, or_comm, ← List.mem_append, he]
      simp [maskedCut]
    cases b <;> simp [postWave59WitnessPath, letter, axis] at hd
  · rintro ⟨x, y, e, p, r, i, j, π, σ, eq, hp, hr, h, _⟩
    obtain ⟨rfl, rfl⟩ := noCut (π := π) (σ := σ) hp hr (by
      rw [e, ← eq]
      exact List.isRotated_append)
    exact h.elim (fun h => h.1 rfl) (fun h => h.1 rfl)

end Witness

end Paley.Arithmetic.Row5KloostermanHyperbolaClosurePush
