/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Quartet.PairChartMixed
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Tactic.ComputeDegree
import Mathlib.FieldTheory.RatFunc.Valuation
import Mathlib.RingTheory.Valuation.ExtendToLocalization
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-!
# Hasse's inequality for the Legendre family

Write `f(t) = t(t - 1)(t - l)` and `d = f(X)`.
We use Manin's degree argument on the quadratic twist `d y² = f(x)`.
The coordinates `(d x, d² y)` put the twist in Weierstrass form over the rational function field.
Thus `P = (X, 1)` and `Q = (X^p, d^((p-1)/2))` in twist coordinates generate a group of
points whose original Legendre abscissas are rational functions.

* The degree of an abscissa is the sum of its pole orders, weighted by residue degrees.
* The sum and product formulas for the abscissas of `A ± B` give a local height identity.
 The product formula cancels its denominator when we sum over places.
* Euler's criterion bounds the degrees of `Q ± P` from below.
 The parallelogram law forces equality in both bounds and determines the degree of
 `m • Q + n • P` for all integers `m, n`.
 Nonnegativity at `(2, S)`, where `S` is the character sum, gives Hasse's inequality.
-/

namespace Paley.Arithmetic

open Polynomial UniqueFactorizationMonoid WithZero
open scoped nonZeroDivisors

noncomputable section

local notation "Γ" => WithZero (Multiplicative ℤ)

section Places

variable {F : Type*} [Field F] [DecidableEq F]

-- At finite places we count normalized factors. Other indices give the trivial valuation.
-- The logarithm of a multiplicative valuation is the negative of the order of vanishing.
private def ord (q a : F[X]) : ℕ := (normalizedFactors a).count q

private lemma ord_eq {q a : F[X]} (hq : Prime q) (hn : normalize q = q) :
    ord q a = multiplicity q a := by
  rw [multiplicity_eq_count_normalizedFactors hq.irreducible, hn, ord]

private lemma ord_add (q a b : F[X]) (ha : a ≠ 0) (hb : b ≠ 0) (hc : a + b ≠ 0) :
    min (ord q a) (ord q b) ≤ ord q (a + b) := by
  by_cases h : q ∈ normalizedFactors a
  · have hp := prime_of_normalized_factor q h
    have hn := normalize_normalized_factor q h
    have hle : min (emultiplicity q a) (emultiplicity q b) ≤ emultiplicity q (a + b) :=
      min_le_emultiplicity_add
    rw [(FiniteMultiplicity.of_prime_left hp ha).emultiplicity_eq_multiplicity,
      (FiniteMultiplicity.of_prime_left hp hb).emultiplicity_eq_multiplicity,
      (FiniteMultiplicity.of_prime_left hp hc).emultiplicity_eq_multiplicity] at hle
    simp only [ord_eq hp hn]
    simpa only [min_le_iff, ENat.natCast_le_natCast] using hle
  · simp [ord, Multiset.count_eq_zero.mpr h]

private def polyVal (q : F[X]) : Valuation F[X] Γ where
  toFun a := if a = 0 then 0 else exp (-(ord q a : ℤ))
  map_zero' := by simp
  map_one' := by simp [ord]
  map_mul' a b := by
    by_cases ha : a = 0
    · simp [ha]
    by_cases hb : b = 0
    · simp [hb]
    simp [ord, ha, hb, normalizedFactors_mul ha hb, exp_add, mul_comm]
  map_add_le_max' a b := by
    by_cases ha : a = 0
    · simp [ha]
    by_cases hb : b = 0
    · simp [hb]
    by_cases hc : a + b = 0
    · simp [hc]
    simp only [ha, hb, hc, ↓reduceIte, le_max_iff, exp_le_exp, neg_le_neg_iff,
      Nat.cast_le]
    exact min_le_iff.mp (ord_add q a b ha hb hc)

private def finiteVal (q : F[X]) : Valuation (RatFunc F) Γ :=
  (polyVal q).extendToLocalization (S := F[X]⁰) (by
    intro a ha
    change (if a = 0 then (0 : Γ) else exp (-(ord q a : ℤ))) ≠ 0
    simp [mem_nonZeroDivisors_iff_ne_zero.mp ha]) _

private lemma finiteVal_poly (q : F[X]) {a : F[X]} (ha : a ≠ 0) :
    finiteVal q (algebraMap F[X] (RatFunc F) a) = exp (-(ord q a : ℤ)) := by
  rw [finiteVal, Valuation.extendToLocalization_apply_map_apply]
  exact ite_eq_right ha

private lemma finiteVal_log (q : F[X]) {x : RatFunc F} (hx : x ≠ 0) :
    log (finiteVal q x) = (ord q x.denom : ℤ) - ord q x.num := by
  conv_lhs => rw [← x.num_div_denom]
  rw [map_div₀, finiteVal_poly q (RatFunc.num_ne_zero hx),
    finiteVal_poly q x.denom_ne_zero, log_div exp_ne_zero exp_ne_zero, log_exp, log_exp]
  ring

private lemma sum_ord (a : F[X]) (s : Finset F[X])
    (hs : ∀ q ∈ normalizedFactors a, q ∈ s) :
    ∑ q ∈ s, (q.natDegree : ℤ) * ord q a = a.natDegree := by
  have sub : (normalizedFactors a).toFinset ⊆ s :=
    fun q h => hs q (Multiset.mem_toFinset.mp h)
  rw [← Finset.sum_subset sub (by
    intro q _ h
    simp [ord, Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr h)])]
  have h := sum_natDegree_normalizedFactors a
  rw [Finset.sum_multiset_map_count] at h
  simpa only [ord, smul_eq_mul, mul_comm, Nat.cast_sum, Nat.cast_mul] using
    congrArg Nat.cast (α := ℕ) (β := ℤ) h

private def ratDeg (x : RatFunc F) : ℕ :=
  max x.num.natDegree x.denom.natDegree

private def places (x : RatFunc F) : Finset F[X] :=
  (normalizedFactors x.num).toFinset ∪ (normalizedFactors x.denom).toFinset

private def H {K : Type*} [Field K] (v : Valuation K Γ) (x : K) : Γ := max 1 (v x)

private lemma H_ne {K : Type*} [Field K] (v : Valuation K Γ) (x : K) : H v x ≠ 0 :=
  ne_of_gt (lt_of_lt_of_le one_pos (le_max_left ..))

private lemma log_H {K : Type*} [Field K] (v : Valuation K Γ) (x : K) :
    log (H v x) = max 0 (log (v x)) := by
  by_cases h : v x = 0
  · simp [H, h]
  have hm : Monotone (exp : ℤ → Γ) := fun _ _ => exp_le_exp.mpr
  apply (show StrictMono (exp : ℤ → Γ) from fun _ _ => exp_lt_exp.mpr).injective
  rw [exp_log (H_ne v x), hm.map_max, exp_zero, exp_log h]
  rfl

private lemma finite_pole (q : F[X]) (x : RatFunc F) :
    log (H (finiteVal q) x) = ord q x.denom := by
  by_cases hx : x = 0
  · simp [hx, H, ord]
  rw [log_H, finiteVal_log q hx]
  by_cases h : q ∈ normalizedFactors x.denom
  · have hn : q ∉ normalizedFactors x.num := fun hn =>
      (prime_of_normalized_factor q h).not_isUnit
        (x.isCoprime_num_denom.isUnit_of_dvd' (dvd_of_mem_normalizedFactors hn)
          (dvd_of_mem_normalizedFactors h))
    simp [ord, Multiset.count_eq_zero.mpr hn]
  · simp [ord, Multiset.count_eq_zero.mpr h]

set_option linter.style.openClassical false
open scoped Classical

private def total (s : Finset F[X]) (f : Valuation (RatFunc F) Γ → ℤ) : ℤ :=
  (∑ q ∈ s, (q.natDegree : ℤ) * f (finiteVal q)) + f (RatFunc.inftyValuation F)

omit [DecidableEq F] in
private lemma log_inf (x : RatFunc F) :
    log (RatFunc.inftyValuation F x) = x.intDegree := by
  by_cases hx : x = 0
  · simp [hx]
  rw [RatFunc.inftyValuation_apply, RatFunc.inftyValuation_of_ne_zero F hx, log_exp]

private lemma ratDeg_eq_sum_poles {x : RatFunc F} {s : Finset F[X]} (hs : places x ⊆ s) :
    total s (fun v => log (H v x)) = ratDeg x := by
  unfold total
  simp only [finite_pole, log_H (RatFunc.inftyValuation F), log_inf]
  rw [sum_ord x.denom s fun q h => hs (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr h))]
  unfold ratDeg RatFunc.intDegree
  omega

private lemma valuation_product_formula {x : RatFunc F} (hx : x ≠ 0)
    {s : Finset F[X]} (hs : places x ⊆ s) : total s (fun v => log (v x)) = 0 := by
  unfold total
  simp only [finiteVal_log _ hx, mul_sub, Finset.sum_sub_distrib, log_inf]
  rw [sum_ord x.denom s fun q h => hs (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr h)),
    sum_ord x.num s fun q h => hs (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr h))]
  unfold RatFunc.intDegree
  ring

private def ConstantVal (v : Valuation (RatFunc F) Γ) : Prop :=
  ∀ a : F, a ≠ 0 → v (RatFunc.C a) = 1

private lemma finite_const (q : F[X]) : ConstantVal (finiteVal q) := by
  intro a ha
  have hu := isUnit_C.mpr (isUnit_iff_ne_zero.mpr ha)
  rw [← RatFunc.algebraMap_C, finiteVal_poly q hu.ne_zero]
  simp [ord, normalizedFactors_of_isUnit hu]

private lemma total_congr {f g : Valuation (RatFunc F) Γ → ℤ} (s : Finset F[X])
    (h : ∀ v, ConstantVal v → f v = g v) : total s f = total s g := by
  unfold total
  rw [h _ (fun _ ha => RatFunc.inftyValuation.C F ha)]
  exact congrArg (· + _) (Finset.sum_congr rfl fun q _ =>
    congrArg (_ * ·) (h _ (finite_const q)))

private lemma total_add (s : Finset F[X]) (f g : Valuation (RatFunc F) Γ → ℤ) :
    total s (fun v => f v + g v) = total s f + total s g := by
  simp only [total, mul_add, Finset.sum_add_distrib]
  ring

end Places

section Local

variable {K : Type*} [Field K] (v : Valuation K Γ)

private lemma H_one (x : K) : 1 ≤ H v x := le_max_left ..

private lemma ultrametric_sum_prod (x y : K) :
    H v x * H v y = max 1 (max (v (x + y)) (v (x * y))) := by
  have hx := H_one v x
  have hy := H_one v y
  have h₁ : v x ≤ H v x := le_max_right ..
  have h₂ : v y ≤ H v y := le_max_right ..
  rw [map_mul]
  apply le_antisymm
  · unfold H
    rcases le_total (v x) 1 with a | a <;> rcases le_total (v y) 1 with b | b
    · rw [max_eq_left a, max_eq_left b, one_mul]
      exact le_max_left ..
    · rw [max_eq_left a, max_eq_right b, one_mul]
      rcases b.eq_or_lt with e | e
      · exact e.ge.trans (le_max_left ..)
      rw [v.map_add_eq_of_lt_right (a.trans_lt e)]
      exact le_max_of_le_right (le_max_left ..)
    · rw [max_eq_right a, max_eq_left b, mul_one]
      rcases a.eq_or_lt with e | e
      · exact e.ge.trans (le_max_left ..)
      rw [v.map_add_eq_of_lt_left (b.trans_lt e)]
      exact le_max_of_le_right (le_max_left ..)
    · rw [max_eq_right a, max_eq_right b]
      exact le_max_of_le_right (le_max_right ..)
  · refine max_le (one_le_mul_of_one_le_of_one_le hx hy) (max_le (v.map_add_le ?_ ?_) ?_)
    · exact h₁.trans (le_mul_of_one_le_right zero_le hy)
    · exact h₂.trans (le_mul_of_one_le_left zero_le hx)
    · gcongr

private def sumNum (l x y : K) : K :=
  2 * ((x + y) * (x * y + l) - 2 * (1 + l) * (x * y))

private lemma small_prod {a b : K} (ha : v a < 1) (hb : v b ≤ 1) : v (a * b) < 1 := by
  rw [map_mul]
  exact (mul_le_of_le_one_right zero_le hb).trans_lt ha

-- If x - y and xy - l vanish in the residue field, vanishing of the sum numerator
-- would give x + y = 1 + l there, hence (1 - l)² = 0.
private lemma no_common_zero {l x y : K} (h2 : v 2 = 1) (hl : v l = 1)
    (hl1 : v (1 - l) = 1) (hs : v (x + y) ≤ 1)
    (hd : v (x - y) < 1) (ht : v (x * y - l) < 1) : ¬v (sumNum l x y) < 1 := by
  intro hn
  have ha : v (1 + l) ≤ 1 := v.map_add_le (map_one v).le hl.le
  have hb : v (x + y - (1 + l)) < 1 := by
    have h := v.map_sub_lt hn (small_prod v ht (v.map_sub_le
      (show v (2 * (x + y)) ≤ 1 by rw [map_mul, h2, one_mul]; exact hs)
      (show v (2 ^ 2 * (1 + l)) ≤ 1 by rw [map_mul, map_pow, h2, one_pow, one_mul]; exact ha)))
    rw [show sumNum l x y - (x * y - l) * (2 * (x + y) - 2 ^ 2 * (1 + l)) =
      2 ^ 2 * l * (x + y - (1 + l)) by unfold sumNum; ring,
      map_mul, map_mul, map_pow, h2, hl, one_pow, one_mul, one_mul] at h
    exact h
  have h := v.map_sub_lt (v.map_add_lt (small_prod v hd hd.le)
    (small_prod v ht (show v (2 ^ 2) ≤ 1 by rw [map_pow, h2, one_pow])))
    (small_prod v hb (v.map_add_le hs ha))
  rw [show (x - y) * (x - y) + (x * y - l) * 2 ^ 2 -
    (x + y - (1 + l)) * (x + y + (1 + l)) = (1 - l) ^ 2 by ring,
    map_pow, hl1, one_pow] at h
  exact lt_irrefl _ h

-- The three homogeneous coordinates here are the denominator and the two numerators.
-- This identity also holds on the diagonal, where the first coordinate vanishes.
private lemma local_parallelogram {l : K} (h2 : v 2 = 1) (hl : v l = 1)
    (hl1 : v (1 - l) = 1) (x y : K) :
    max (v ((x - y) ^ 2)) (max (v (sumNum l x y)) (v ((x * y - l) ^ 2))) =
      (H v x * H v y) ^ 2 := by
  let m := H v x * H v y
  have hm : 1 ≤ m := one_le_mul_of_one_le_of_one_le (H_one v x) (H_one v y)
  have hsum : m = max 1 (max (v (x + y)) (v (x * y))) := ultrametric_sum_prod v x y
  have hdif : m = max 1 (max (v (x - y)) (v (x * y))) := by
    simpa only [H, v.map_neg, mul_neg, sub_eq_add_neg, m] using ultrametric_sum_prod v x (-y)
  have hs : v (x + y) ≤ m := hsum ▸ le_max_of_le_right (le_max_left ..)
  have hp : v (x * y) ≤ m := hsum ▸ le_max_of_le_right (le_max_right ..)
  have hd : v (x - y) ≤ m := hdif ▸ le_max_of_le_right (le_max_left ..)
  rw [map_pow, map_pow]
  change _ = m ^ 2
  apply le_antisymm
  · refine max_le (by gcongr) (max_le ?_ ?_)
    · rw [sumNum, map_mul, h2, one_mul, sq]
      apply v.map_sub_le
      · rw [map_mul]
        exact mul_le_mul hs (v.map_add_le hp (hl.le.trans hm)) zero_le zero_le
      · rw [map_mul, map_mul, h2, one_mul]
        exact mul_le_mul (v.map_add_le ((map_one v).le.trans hm) (hl.le.trans hm))
          hp zero_le zero_le
    · exact pow_le_pow_left₀ zero_le (v.map_sub_le hp (hl.le.trans hm)) _
  · by_contra! h
    obtain ⟨hd', hn, ht⟩ := (show v (x - y) < m ∧ v (sumNum l x y) < m ^ 2 ∧
        v (x * y - l) < m by
      simpa only [max_lt_iff, sq_lt_sq₀ zero_le zero_le] using h)
    rcases hm.eq_or_lt with e | e
    · rw [← e, one_pow] at hn
      exact no_common_zero v h2 hl hl1 (hs.trans e.ge) (hd'.trans_eq e.symm)
        (ht.trans_eq e.symm) hn
    · have hxy : v (x * y) < m := by
        simpa only [sub_add_cancel] using v.map_add_lt ht (hl.trans_lt e)
      exact (max_lt e (max_lt hd' hxy)).ne hdif.symm

end Local

section Heights

variable {F : Type*} [Field F]
set_option linter.style.openClassical false
open scoped Classical

private lemma height_law {l : F} (h2 : (2 : F) ≠ 0) (hl : l ≠ 0) (hl1 : l ≠ 1)
    (x y u w d : RatFunc F) (hd : d ≠ 0)
    (he : ∀ v : Valuation (RatFunc F) Γ,
      H v u * H v w * v d =
        max (v ((x - y) ^ 2)) (max (v (sumNum (RatFunc.C l) x y))
          (v ((x * y - RatFunc.C l) ^ 2)))) :
    ratDeg u + ratDeg w = 2 * ratDeg x + 2 * ratDeg y := by
  let s := places u ∪ places w ∪ places d ∪ places x ∪ places y
  have h := total_congr (f := fun v => log (H v u) + log (H v w) + log (v d))
    (g := fun v => (log (H v x) + log (H v y)) + (log (H v x) + log (H v y))) s (by
      intro v hv
      have h₂ : v 2 = 1 := by simpa only [map_ofNat] using hv _ h2
      have h₁ : v (1 - RatFunc.C l) = 1 := by simpa using hv _ (sub_ne_zero.mpr hl1.symm)
      rw [← log_mul (H_ne v u) (H_ne v w),
        ← log_mul (mul_ne_zero (H_ne v u) (H_ne v w)) ((v.zero_iff).not.mpr hd), he,
        local_parallelogram v h₂ (hv _ hl) h₁, log_pow, log_mul (H_ne v x) (H_ne v y),
        two_smul])
  simp only [total_add] at h
  rw [ratDeg_eq_sum_poles (x := u) (by unfold s; grind),
    ratDeg_eq_sum_poles (x := w) (by unfold s; grind),
    valuation_product_formula hd (by unfold s; grind),
    ratDeg_eq_sum_poles (x := x) (by unfold s; grind),
    ratDeg_eq_sum_poles (x := y) (by unfold s; grind)] at h
  omega

private lemma ratDeg_add {l : F} (h2 : (2 : F) ≠ 0) (hl : l ≠ 0) (hl1 : l ≠ 1)
    {x y u w : RatFunc F} (hxy : x ≠ y)
    (hs : (u + w) * (x - y) ^ 2 = sumNum (RatFunc.C l) x y)
    (hp : (u * w) * (x - y) ^ 2 = (x * y - RatFunc.C l) ^ 2) :
    ratDeg u + ratDeg w = 2 * ratDeg x + 2 * ratDeg y := by
  apply height_law h2 hl hl1 x y u w _ (pow_ne_zero 2 (sub_ne_zero.mpr hxy))
  intro v
  rw [ultrametric_sum_prod, ← max_mul_mul_right, ← max_mul_mul_right, one_mul,
    ← map_mul, ← map_mul, hs, hp]

private lemma ratDeg_zero : ratDeg (0 : RatFunc F) = 0 := by simp [ratDeg]

private lemma ratDeg_double {l : F} (h2 : (2 : F) ≠ 0) (hl : l ≠ 0) (hl1 : l ≠ 1)
    {x u : RatFunc F} (hd : sumNum (RatFunc.C l) x x ≠ 0)
    (he : u * sumNum (RatFunc.C l) x x = (x * x - RatFunc.C l) ^ 2) :
    ratDeg u = 4 * ratDeg x := by
  have h := height_law h2 hl hl1 x x u 0 _ hd (by
    intro v
    simp only [H, map_zero, max_eq_left (zero_le : (0 : Γ) ≤ 1), mul_one, sub_self,
      zero_pow (by decide : 2 ≠ 0), max_eq_right (zero_le : (0 : Γ) ≤ _),
      ← max_mul_mul_right, one_mul, ← map_mul, he])
  rw [ratDeg_zero] at h
  omega

end Heights

open WeierstrassCurve.Affine

section Twist

variable {K : Type*} [Field K]

private def cubic (l x : K) : K := x * (x - 1) * (x - l)

private def twist (l d : K) : WeierstrassCurve.Affine K where
  a₁ := 0
  a₂ := -(1 + l) * d
  a₃ := 0
  a₄ := l * d ^ 2
  a₆ := 0

private def abscissa {l d : K} : (twist l d).Point → K
  | .zero => 0
  | .some x _ _ => x / d

private lemma negY_twist (l d x y : K) : (twist l d).negY x y = -y := by
  simp [twist, negY]

private lemma twist_eq {l d x y : K} (hd : d ≠ 0) (h : (twist l d).Nonsingular x y) :
    y ^ 2 / d ^ 3 = cubic l (x / d) := by
  have e := ((twist l d).equation_iff x y).mp h.left
  simp only [twist, zero_mul, add_zero] at e
  rw [e, cubic]
  field_simp
  ring

private lemma twist_point {l d x y : K} (h2 : (2 : K) ≠ 0) (hd : d ≠ 0) (hy : y ≠ 0)
    (he : d * y ^ 2 = cubic l x) : (twist l d).Nonsingular (d * x) (d ^ 2 * y) := by
  rw [nonsingular_iff', equation_iff]
  simp only [twist, zero_mul, add_zero]
  refine ⟨?_, Or.inr (mul_ne_zero h2 (mul_ne_zero (pow_ne_zero _ hd) hy))⟩
  unfold cubic at he
  linear_combination d ^ 3 * he

variable [DecidableEq K]

private lemma secant {l d x y z t : K} (hd : d ≠ 0)
    (h : (twist l d).Nonsingular x y) (k : (twist l d).Nonsingular z t) (hx : x ≠ z) :
    abscissa (.some x y h + .some z t k) * (x / d - z / d) ^ 2 =
      (y - t) ^ 2 / d ^ 3 - (x / d + z / d - 1 - l) * (x / d - z / d) ^ 2 := by
  rw [Point.add_of_X_ne hx, abscissa, slope_of_X_ne hx, addX]
  simp only [twist, zero_mul, add_zero]
  rw [← sub_div]
  have hne := sub_ne_zero.mpr hx
  field_simp
  ring

private lemma secant_reduced {l d x y z t : K} (hd : d ≠ 0)
    (h : (twist l d).Nonsingular x y) (k : (twist l d).Nonsingular z t) (hx : x ≠ z) :
    abscissa (.some x y h + .some z t k) * (x / d - z / d) ^ 2 =
      (x / d + z / d) * (x / d * (z / d) + l) - 2 * (1 + l) * (x / d * (z / d)) -
        2 * (y * t / d ^ 3) := by
  rw [secant hd h k hx, show (y - t) ^ 2 / d ^ 3 =
      y ^ 2 / d ^ 3 + t ^ 2 / d ^ 3 - 2 * (y * t / d ^ 3) by ring,
    twist_eq hd h, twist_eq hd k]
  unfold cubic
  ring

private lemma secant_pair {l d x y z t : K} (hd : d ≠ 0)
    (h : (twist l d).Nonsingular x y) (k : (twist l d).Nonsingular z t) (hx : x ≠ z) :
    let u := abscissa (.some x y h + .some z t k)
    let w := abscissa (.some x y h - .some z t k)
    let a := x / d
    let b := z / d
    (u + w) * (a - b) ^ 2 = sumNum l a b ∧
      u * w * (a - b) ^ 2 = (a * b - l) ^ 2 := by
  intro u w a b
  let m := (a + b) * (a * b + l) - 2 * (1 + l) * (a * b)
  let r := y * t / d ^ 3
  have hu : u * (a - b) ^ 2 = m - 2 * r := secant_reduced hd h k hx
  have hw : w * (a - b) ^ 2 = m + 2 * r := by
    unfold w
    rw [sub_eq_add_neg, Point.neg_some, secant_reduced hd h _ hx, negY_twist,
      mul_neg, neg_div, mul_neg, sub_neg_eq_add]
  have hr : r ^ 2 = cubic l a * cubic l b := by
    unfold r a b
    rw [← twist_eq hd h, ← twist_eq hd k]
    ring
  constructor
  · rw [add_mul, hu, hw]
    unfold m sumNum
    ring
  · have hab : a ≠ b := (div_left_inj₀ hd).not.mpr hx
    apply mul_right_cancel₀ (pow_ne_zero 2 (sub_ne_zero.mpr hab))
    rw [show u * w * (a - b) ^ 2 * (a - b) ^ 2 =
      u * (a - b) ^ 2 * (w * (a - b) ^ 2) by ring, hu, hw,
      show (m - 2 * r) * (m + 2 * r) = m ^ 2 - 4 * r ^ 2 by ring, hr]
    unfold m cubic
    ring

private lemma tangent {l d x y : K} (h2 : (2 : K) ≠ 0) (hd : d ≠ 0)
    (h : (twist l d).Nonsingular x y) (hy : y ≠ 0) :
    abscissa (.some x y h + .some x y h) * sumNum l (x / d) (x / d) =
      (x / d * (x / d) - l) ^ 2 := by
  have hne : y ≠ (twist l d).negY x y := by
    rw [negY_twist, ← sub_ne_zero, sub_neg_eq_add, ← two_mul]
    exact mul_ne_zero h2 hy
  have hD : sumNum l (x / d) (x / d) = 2 ^ 2 * cubic l (x / d) := by
    unfold sumNum cubic
    ring
  rw [Point.add_self_of_Y_ne hne, abscissa, slope_of_Y_ne rfl hne, negY_twist,
    sub_neg_eq_add, ← two_mul, addX, hD, ← twist_eq hd h]
  simp only [twist, zero_mul, add_zero, sub_zero]
  have e := twist_eq hd h
  unfold cubic at e
  field_simp at e ⊢
  linear_combination 4 * (d * (1 + l) - 2 * x) * e

end Twist

section Points

variable {F : Type*} [Field F] {l : F} {d : RatFunc F}

private def ptDeg (P : (twist (RatFunc.C l) d).Point) : ℕ := ratDeg (abscissa P)

private lemma ptDeg_neg (P : (twist (RatFunc.C l) d).Point) :
    ptDeg (-P) = ptDeg P := by cases P <;> rfl

private lemma ratDeg_const (c : F) : ratDeg (RatFunc.C c) = 0 := by
  rw [← RatFunc.algebraMap_C]
  simp [ratDeg]

private lemma ratDeg_root {x : RatFunc F} (h : cubic (RatFunc.C l) x = 0) :
    ratDeg x = 0 := by
  simp only [cubic, mul_eq_zero, sub_eq_zero] at h
  rcases h with (rfl | rfl) | rfl
  · exact ratDeg_zero
  · simpa using ratDeg_const (1 : F)
  · exact ratDeg_const l

private lemma two_rat {F : Type*} [Field F] (h : (2 : F) ≠ 0) : (2 : RatFunc F) ≠ 0 := by
  simpa only [map_ofNat, ne_eq, map_eq_zero] using (show RatFunc.C (2 : F) ≠ 0 by
    exact (map_ne_zero_iff RatFunc.C RatFunc.C_injective).mpr h)

variable [DecidableEq (RatFunc F)]

private lemma point_double (h2 : (2 : F) ≠ 0) (hl : l ≠ 0) (hl1 : l ≠ 1)
    (hd : d ≠ 0) (P : (twist (RatFunc.C l) d).Point) :
    ptDeg (P + P) = 4 * ptDeg P := by
  cases P with
  | zero =>
    change ratDeg (0 : RatFunc F) = 4 * ratDeg (0 : RatFunc F)
    rw [ratDeg_zero, mul_zero]
  | some x y h =>
    by_cases hy : y = 0
    · subst y
      have hneg : (0 : RatFunc F) = (twist (RatFunc.C l) d).negY x 0 := by
        rw [negY_twist, neg_zero]
      rw [Point.add_self_of_Y_eq hneg]
      have hr := (twist_eq hd h).symm
      rw [zero_pow (by decide : 2 ≠ 0), zero_div] at hr
      change ratDeg (0 : RatFunc F) = 4 * ratDeg (x / d)
      rw [ratDeg_zero, ratDeg_root hr, mul_zero]
    · exact ratDeg_double h2 hl hl1 (by
        rw [abscissa, show sumNum (RatFunc.C l) (x / d) (x / d) =
          2 ^ 2 * cubic (RatFunc.C l) (x / d) by unfold sumNum cubic; ring, ← twist_eq hd h]
        exact mul_ne_zero (pow_ne_zero _ (two_rat h2))
          (div_ne_zero (pow_ne_zero _ hy) (pow_ne_zero _ hd)))
        (tangent (two_rat h2) hd h hy)

private lemma parallelogram (h2 : (2 : F) ≠ 0) (hl : l ≠ 0) (hl1 : l ≠ 1)
    (hd : d ≠ 0) (P Q : (twist (RatFunc.C l) d).Point) :
    ptDeg (P + Q) + ptDeg (P - Q) = 2 * ptDeg P + 2 * ptDeg Q := by
  have h0 : ptDeg (0 : (twist (RatFunc.C l) d).Point) = 0 := ratDeg_zero
  cases P with
  | zero =>
    rw [← Point.zero_def, zero_add, zero_sub, h0, ptDeg_neg]
    ring
  | some x y h =>
    cases Q with
    | zero =>
      rw [← Point.zero_def, add_zero, sub_zero, h0]
      ring
    | some z t k =>
      by_cases hx : x = z
      · rcases (Point.X_eq_iff (h₁ := h) (h₂ := k)).mp hx with e | e
        · rw [e, sub_self, h0, point_double h2 hl hl1 hd]
          ring
        · rw [e, neg_add_cancel, h0, sub_eq_add_neg, ← neg_add, ptDeg_neg, ptDeg_neg,
            point_double h2 hl hl1 hd]
          ring
      · obtain ⟨hs, hp⟩ := secant_pair hd h k hx
        exact ratDeg_add h2 hl hl1 ((div_left_inj₀ hd).not.mpr hx) hs hp

end Points

section Frobenius

variable {p : ℕ} [Fact p.Prime]

private def leg (l : ZMod p) : (ZMod p)[X] := X * (X - 1) * (X - C l)

private lemma leg_ne (l : ZMod p) : leg l ≠ 0 := by
  unfold leg
  exact mul_ne_zero (mul_ne_zero X_ne_zero (by simpa using X_sub_C_ne_zero (1 : ZMod p)))
    (X_sub_C_ne_zero l)

private lemma leg_eval (l c : ZMod p) : (leg l).eval c = cubic l c := by
  simp [leg, cubic]

private lemma leg_frob (l : ZMod p) :
    leg l ^ p = X ^ p * (X ^ p - 1) * (X ^ p - C l) := by
  rw [leg, mul_pow, mul_pow, sub_pow_char, sub_pow_char, one_pow, ← map_pow, ZMod.pow_card]

private def secNum (l e : ZMod p) : (ZMod p)[X] :=
  leg l * (leg l ^ (p / 2) - C e) ^ 2 - (X ^ p + X - 1 - C l) * (X ^ p - X) ^ 2

private lemma half (hp : 5 ≤ p) : 1 + p / 2 * 2 = p := by
  have h := (Fact.out : p.Prime).eq_two_or_odd
  omega

private lemma secNum_degree (hp : 5 ≤ p) (l e : ZMod p) :
    (secNum l e).natDegree = 2 * p + 1 := by
  have hpow : leg l * (leg l ^ (p / 2)) ^ 2 = leg l ^ p := by
    rw [← pow_mul]
    conv_lhs => lhs; rw [← pow_one (leg l)]
    rw [← pow_add, half hp]
  let low := X ^ p * (X ^ 2 - 2 * (1 + C l) * X + C l) - X ^ 3 +
    (1 + C l) * X ^ 2 + leg l * (C e ^ 2 - 2 * C e * leg l ^ (p / 2))
  have he : secNum l e = X ^ (2 * p + 1) + low := by
    rw [secNum, pow_succ X (2 * p), mul_comm 2 p, pow_mul]
    unfold low
    have hf := hpow.trans (leg_frob l)
    linear_combination hf
  have hlow : low.natDegree ≤ 2 * p := by
    unfold low leg
    compute_degree
    omega
  rw [he, natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
  rw [natDegree_X_pow]
  omega

private lemma root_leg_le {l : ZMod p} (hl : l ≠ 0) (hl1 : l ≠ 1) (c : ZMod p) :
    rootMultiplicity c (leg l) ≤ 1 := by
  have h := leg_ne l
  unfold leg at h ⊢
  rw [rootMultiplicity_mul h, rootMultiplicity_mul (left_ne_zero_of_mul h)]
  have hX : rootMultiplicity c X = if c = 0 then 1 else 0 := by
    simpa using (rootMultiplicity_X_sub_C (x := c) (y := (0 : ZMod p)))
  have hY : rootMultiplicity c (X - 1) = if c = 1 then 1 else 0 := by
    simpa using (rootMultiplicity_X_sub_C (x := c) (y := (1 : ZMod p)))
  rw [hX, hY, rootMultiplicity_X_sub_C]
  split_ifs <;> grind

private lemma two_zmod (hp : 5 ≤ p) : (2 : ZMod p) ≠ 0 := by
  have h : ¬p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  simpa using (ZMod.natCast_eq_zero_iff 2 p).not.mpr h

-- At c the unreduced denominator has a double zero. If χ(f(c)) differs from the
-- sign e, the numerator is a unit at c or has a simple zero at a branch point.
private lemma finite_lower (hp : 5 ≤ p) {l : ZMod p} (hl : l ≠ 0) (hl1 : l ≠ 1)
    {e : ℤ} (he : e = 1 ∨ e = -1) (c : ZMod p) {b : (ZMod p)[X]} (hb : b ≠ 0)
    (hd : (X ^ p - X) ^ 2 ∣ leg l * (leg l ^ (p / 2) - C (e : ZMod p)) ^ 2 * b) :
    1 - e * quadraticChar (ZMod p) (cubic l c) ≤ (rootMultiplicity c b : ℤ) := by
  let χ := quadraticChar (ZMod p) (cubic l c)
  have hc : χ = 0 ∨ χ = 1 ∨ χ = -1 := by
    by_cases h : cubic l c = 0
    · exact Or.inl (quadraticChar_eq_zero_iff.mpr h)
    exact Or.inr (quadraticChar_dichotomy h)
  change 1 - e * χ ≤ _
  by_cases heq : χ = e
  · rcases he with rfl | rfl <;> simp [heq]
  have hχ : (χ : ZMod p) ≠ (e : ZMod p) := by
    have hneg : (1 : ZMod p) ≠ -1 := by
      rw [← sub_ne_zero, sub_neg_eq_add, one_add_one_eq_two]
      exact two_zmod hp
    rcases he with rfl | rfl <;> rcases hc with h | h | h <;>
      simp [h, hneg, Ne.symm hneg] at heq ⊢
  let g := (leg l ^ (p / 2) - C (e : ZMod p)) ^ 2
  have hg : ¬IsRoot g c := by
    have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
    have ht : (χ : ZMod p) = (cubic l c) ^ (p / 2) := by
      simpa only [ZMod.card] using quadraticChar_eq_pow_of_char_ne_two' hchar (cubic l c)
    simp only [IsRoot, g, eval_pow, eval_sub, leg_eval, eval_C, ← ht]
    exact pow_ne_zero _ (sub_ne_zero.mpr hχ)
  have hne : g ≠ 0 := fun h => hg (by simp [h])
  have hmul := mul_ne_zero (leg_ne l) hne
  have hr : 2 ≤ rootMultiplicity c (leg l * g * b) := by
    apply (le_rootMultiplicity_iff (mul_ne_zero hmul hb)).mpr
    have hz : X - C c ∣ X ^ p - X := dvd_iff_isRoot.mpr (by simp [IsRoot, ZMod.pow_card])
    exact (pow_dvd_pow_of_dvd hz 2).trans hd
  rw [rootMultiplicity_mul (mul_ne_zero hmul hb), rootMultiplicity_mul hmul,
    rootMultiplicity_eq_zero hg] at hr
  by_cases hz : χ = 0
  · have := root_leg_le hl hl1 c
    rw [hz, mul_zero]
    omega
  have hh : ¬IsRoot (leg l) c := by
    rw [IsRoot, leg_eval]
    exact fun h => hz (quadraticChar_eq_zero_iff.mpr h)
  rw [rootMultiplicity_eq_zero hh] at hr
  rcases he with rfl | rfl <;> simp only [neg_mul, one_mul] <;> omega

private lemma secant_height (hp : 5 ≤ p) {l : ZMod p} (hl : l ≠ 0) (hl1 : l ≠ 1)
    {e : ℤ} (he : e = 1 ∨ e = -1) (u : RatFunc (ZMod p))
    (hu : u * algebraMap _ _ ((X ^ p - X : (ZMod p)[X]) ^ 2) =
      algebraMap _ _ (secNum l (e : ZMod p))) :
    (p : ℤ) + 1 - e * ∑ c : ZMod p, quadraticChar (ZMod p) (cubic l c) ≤ ratDeg u := by
  have hd := pow_ne_zero 2 (X_pow_sub_X_ne_zero (R := ZMod p) (by omega : 1 < p))
  have h := (RatFunc.num_mul_eq_mul_denom_iff (x := u) hd).mpr
    ((eq_div_iff (RatFunc.algebraMap_ne_zero hd)).mpr hu)
  have ha : secNum l (e : ZMod p) ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by
    rw [secNum_degree hp]; omega)
  have hn := left_ne_zero_of_mul (h ▸ mul_ne_zero ha u.denom_ne_zero :
    u.num * (X ^ p - X) ^ 2 ≠ 0)
  have hdeg := congrArg natDegree h
  rw [natDegree_mul hn hd, natDegree_mul ha u.denom_ne_zero, secNum_degree hp,
    natDegree_pow, natDegree_X_pow_sub_X (by omega)] at hdeg
  have hdvd : (X ^ p - X) ^ 2 ∣ leg l * (leg l ^ (p / 2) - C (e : ZMod p)) ^ 2 *
      u.denom := by
    rw [secNum, sub_mul] at h
    rw [← sub_add_cancel (leg l * _ * u.denom)
      ((X ^ p + X - 1 - C l) * (X ^ p - X) ^ 2 * u.denom), ← h]
    exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have hsum := Finset.sum_le_sum (s := Finset.univ)
    (fun c _ => finite_lower hp hl hl1 he c u.denom_ne_zero hdvd)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
    nsmul_eq_mul, mul_one, ← Finset.mul_sum, ← count_roots, ← Nat.cast_sum,
    Multiset.sum_count_eq_card (s := Finset.univ) (fun _ _ => Finset.mem_univ _)] at hsum
  have := card_roots' u.denom
  unfold ratDeg
  omega

private abbrev embed (p : ℕ) [Fact p.Prime] := algebraMap (ZMod p)[X] (RatFunc (ZMod p))

private lemma embed_leg (l : ZMod p) :
    embed p (leg l) = cubic (RatFunc.C l) (embed p X) := by
  simp only [embed, leg, cubic, map_mul, map_sub, map_one, RatFunc.algebraMap_C]

private lemma frob_eq (hp : 5 ≤ p) (l : ZMod p) :
    embed p (leg l) * (embed p (leg l) ^ (p / 2)) ^ 2 =
      cubic (RatFunc.C l) (embed p X ^ p) := by
  rw [← pow_mul]
  conv_lhs => lhs; rw [← pow_one (embed p (leg l))]
  rw [← pow_add, half hp, ← map_pow, leg_frob]
  simp only [embed, cubic, map_mul, map_sub, map_pow, map_one, RatFunc.algebraMap_C]

private lemma frob_ne (hp : 5 ≤ p) : embed p X ^ p ≠ embed p X := by
  rw [← sub_ne_zero, ← map_pow, ← map_sub]
  exact RatFunc.algebraMap_ne_zero (X_pow_sub_X_ne_zero (by omega))

private lemma ratDeg_embed (a : (ZMod p)[X]) : ratDeg (embed p a) = a.natDegree := by
  simp [ratDeg, embed]

variable [DecidableEq (RatFunc (ZMod p))]

private lemma secant_special (hp : 5 ≤ p) (l e : ZMod p) :
    let d := embed p (leg l)
    let x := embed p X
    let W := twist (RatFunc.C l) d
    ∀ (y : RatFunc (ZMod p)) (h : W.Nonsingular (d * x ^ p) (d ^ 2 * d ^ (p / 2)))
      (k : W.Nonsingular (d * x) y), y = d ^ 2 * RatFunc.C e →
      abscissa (.some _ _ h + .some _ _ k) * embed p ((X ^ p - X) ^ 2) =
        embed p (secNum l e) := by
  intro d x W y h k he
  have hd : d ≠ 0 := RatFunc.algebraMap_ne_zero (leg_ne l)
  have hx : d * x ^ p ≠ d * x := (mul_right_inj' hd).not.mpr (frob_ne hp)
  have hh := secant hd h k hx
  rw [mul_div_cancel_left₀ _ hd, mul_div_cancel_left₀ _ hd] at hh
  rw [map_pow, map_sub, map_pow, hh, secNum]
  have hC (a : ZMod p) : embed p (C a) = RatFunc.C a := RatFunc.algebraMap_C a
  simp only [map_sub, map_pow, map_mul, map_add, map_one, hC]
  rw [he]
  change (d ^ 2 * d ^ (p / 2) - d ^ 2 * RatFunc.C e) ^ 2 / d ^ 3 -
    (x ^ p + x - 1 - RatFunc.C l) * (x ^ p - x) ^ 2 =
    d * (d ^ (p / 2) - RatFunc.C e) ^ 2 -
      (x ^ p + x - 1 - RatFunc.C l) * (x ^ p - x) ^ 2
  congr 1
  field_simp

end Frobenius

section Quadratic

variable {G : Type*} [AddCommGroup G] {q : G → ℤ}

private lemma line_formula
    (law : ∀ a b, q (a + b) + q (a - b) = 2 * q a + 2 * q b)
    (a b : G) (n : ℤ) :
    q (a + n • b) = q a + n * (q (a + b) - q a - q b) + n ^ 2 * q b := by
  let f (k : ℤ) := q (a + k • b)
  let g (k : ℤ) := q a + k * (q (a + b) - q a - q b) + k ^ 2 * q b
  have step (k : ℤ) : f (k + 1) + f (k - 1) = 2 * f k + 2 * q b := by
    simpa only [f, add_zsmul, one_zsmul, ← add_assoc, sub_eq_add_neg, neg_zsmul]
      using law (a + k • b) b
  have poly (k : ℤ) : g (k + 1) + g (k - 1) = 2 * g k + 2 * q b := by
    unfold g
    ring
  suffices f n = g n ∧ f (n + 1) = g (n + 1) from this.left
  induction n using Int.induction_on with
  | zero =>
    simp [f, g]
    ring
  | succ k ih =>
    refine ⟨ih.right, ?_⟩
    have h := step (k + 1)
    have j := poly (k + 1)
    rw [add_sub_cancel_right] at h j
    omega
  | pred k ih =>
    have h := step (-k)
    have j := poly (-k)
    rw [sub_add_cancel]
    exact ⟨by omega, ih.left⟩

private lemma quadratic_bound (law : ∀ a b, q (a + b) + q (a - b) = 2 * q a + 2 * q b)
    (hn : ∀ a, 0 ≤ q a) (P Q : G) (hP : q P = 1) (S : ℤ)
    (hplus : q Q + 1 - S ≤ q (Q + P)) (hminus : q Q + 1 + S ≤ q (Q - P)) :
    S ^ 2 ≤ 4 * q Q := by
  have h0 : q 0 = 0 := by
    have h := law 0 0
    simp only [zero_add, sub_self] at h
    omega
  have hsum : q (Q + P) = q Q + 1 - S := by
    have := law Q P
    omega
  have form (m n : ℤ) : q (m • Q + n • P) = m ^ 2 * q Q - m * n * S + n ^ 2 := by
    have hm := line_formula law 0 Q m
    simp only [zero_add, h0] at hm
    have hpm := line_formula law P Q m
    rw [add_comm P Q, hsum, add_comm P, hP] at hpm
    rw [line_formula law, hpm, hm, hP]
    ring
  have h := hn ((2 : ℤ) • Q + S • P)
  rw [form] at h
  linarith only [h]

end Quadratic

section Bound

variable {p : ℕ} [Fact p.Prime]
set_option linter.style.openClassical false
open scoped Classical

private lemma trace_sq (hp : 5 ≤ p) {l : ZMod p} (hl : l ≠ 0) (hl1 : l ≠ 1) :
    (∑ c : ZMod p, quadraticChar (ZMod p) (cubic l c)) ^ 2 ≤ 4 * (p : ℤ) := by
  let d := embed p (leg l)
  let x := embed p X
  let W := twist (RatFunc.C l) d
  have hd : d ≠ 0 := RatFunc.algebraMap_ne_zero (leg_ne l)
  have h2 := two_zmod hp
  have hP : W.Nonsingular (d * x) (d ^ 2 * 1) :=
    twist_point (two_rat h2) hd one_ne_zero (by rw [one_pow, mul_one]; exact embed_leg l)
  have hQ : W.Nonsingular (d * x ^ p) (d ^ 2 * d ^ (p / 2)) :=
    twist_point (two_rat h2) hd (pow_ne_zero _ hd) (frob_eq hp l)
  let P : W.Point := .some _ _ hP
  let Q : W.Point := .some _ _ hQ
  have hPdeg : ptDeg P = 1 := by
    change ratDeg (d * x / d) = 1
    rw [mul_div_cancel_left₀ _ hd, ratDeg_embed, natDegree_X]
  have hQdeg : ptDeg Q = p := by
    change ratDeg (d * x ^ p / d) = p
    rw [mul_div_cancel_left₀ _ hd]
    unfold x
    rw [← map_pow, ratDeg_embed, natDegree_X_pow]
  conv_rhs => rw [← hQdeg]
  have law (A B : W.Point) : (ptDeg (A + B) : ℤ) + ptDeg (A - B) =
      2 * (ptDeg A : ℤ) + 2 * (ptDeg B : ℤ) := by
    exact_mod_cast parallelogram h2 hl hl1 hd A B
  apply quadratic_bound (q := fun R : W.Point => (ptDeg R : ℤ)) law
    (fun _ => Int.natCast_nonneg _) P Q (by simp only [hPdeg, Nat.cast_one])
  · rw [hQdeg]
    have h := secant_height hp hl hl1 (e := 1) (Or.inl rfl) (abscissa (Q + P))
      (secant_special hp l (1 : ℤ) _ hQ hP (by simp [d]))
    simpa only [ptDeg, one_mul] using h
  · rw [hQdeg]
    have h := secant_height hp hl hl1 (e := -1) (Or.inr rfl) (abscissa (Q - P)) (by
      unfold P Q
      rw [sub_eq_add_neg, Point.neg_some]
      apply secant_special hp l ((-1 : ℤ) : ZMod p)
      simp [W, twist, d])
    simpa only [ptDeg, neg_mul, one_mul, sub_neg_eq_add] using h

end Bound

end

public section

variable {p : ℕ} [Fact p.Prime]

/-- Hasse's bound for the character sum of a nonsingular Legendre cubic. -/
theorem legendre_hasse (hp : 5 ≤ p) (l : ZMod p) (hl : l ≠ 0) (hl1 : l ≠ 1) :
    |∑ z : ZMod p, (quadraticChar (ZMod p) (z * (z - 1) * (z - l)) : ℝ)| ≤
      2 * Real.sqrt p := by
  have h := trace_sq hp hl hl1
  unfold cubic at h
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, mul_pow, Real.sq_sqrt (Nat.cast_nonneg p), show (2 : ℝ) ^ 2 = 4 by norm_num]
  exact_mod_cast h

/-- The normalized quartet trace on the local set has absolute value at most two. -/
theorem legendre_hasse_bound (hp4 : p % 4 = 1) (x : Spectral.localSet (ZMod p)) :
    |Quartet.vertexV (ZMod p) x| ≤ 2 := by
  have hq : Fintype.card (ZMod p) % 4 = 1 := by rwa [ZMod.card]
  have hp : 5 ≤ p := by simpa only [ZMod.card] using Basic.card_ge_five_of_card_mod_four hq
  obtain ⟨hx, hx'⟩ := (Finset.mem_filter.mp x.property).right
  have hx0 : x.val ≠ 0 := by
    intro h
    simp [h] at hx
  have hx1 : x.val ≠ 1 := by
    intro h
    simp [h] at hx'
  have he : Quartet.vertexV (ZMod p) x =
      (1 / Real.sqrt p) * ∑ z : ZMod p,
        (quadraticChar (ZMod p) (z * (z - 1) * (z - x.val)) : ℝ) := by
    rw [Quartet.vertexV, Quartet.quartetV, Fintype.sum_option, ZMod.card]
    simp only [Spectral.projConfR_diag hq, zero_mul, zero_add]
    congr 1
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Spectral.projConfR_none_some hq, Spectral.projConfR_some_some hq,
      Spectral.projConfR_some_some hq, Spectral.projConfR_some_some hq,
      Basic.quadraticChar_sub_comm hq 0 z, Basic.quadraticChar_sub_comm hq 1 z,
      Basic.quadraticChar_sub_comm hq x.val z, sub_zero, one_mul, map_mul, map_mul,
      Int.cast_mul, Int.cast_mul]
  have hs : 0 < Real.sqrt p := by positivity
  rw [he, abs_mul, abs_of_pos (one_div_pos.mpr hs), one_div, inv_mul_le_iff₀ hs, mul_comm]
  exact legendre_hasse hp x.val hx0 hx1

/-- The Legendre input to the mixed-form estimates holds unconditionally. -/
theorem legendreHasseBound_proved : Quartet.LegendreHasseBound :=
  fun _ _ hp4 x => legendre_hasse_bound hp4 x

end

end Paley.Arithmetic
