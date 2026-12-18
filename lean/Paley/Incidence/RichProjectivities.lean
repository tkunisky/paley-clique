/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Paley.Incidence.MobiusChart
import all Paley.Incidence.Interpolation
import all Paley.Incidence.TrajectoryDeriv
import Mathlib.Algebra.Polynomial.Taylor
import all Paley.Incidence.CurveValuations
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.LocalRing.Length
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.LinearCombination

/-!
# Rich projectivities

Theorem 1.3 of the paper. We count the rich graphs on each prime factor separately.
The bound in `intersection_bound` is linear in the two degrees of that factor, so it
sums directly over the factors of the interpolating polynomial.

For a proper intersection, we use the smaller of the two trajectory orders.
At finite order the preceding derivative has order one, and local length bounds the
order of contact. If both orders are infinite, the prime comes from a curve of maps
over the constant field.
-/

open scoped LinearAlgebra.Projectivization MatrixGroups Pointwise

public section

namespace Paley.Incidence

private structure Parameters (M k p d m : ℕ) : Prop where
  large : 3 ≤ k
  pos : 1 ≤ m
  dim : 40 * M * m < d ^ 2
  order : 2 * d < (k - 1) * m
  char : 2 * d < p
  density : M ≤ (k - 2) * d

private lemma parameters_exist {M k p : ℕ} (hk : 4004 ≤ k) (hkM : k ^ 2 ≤ M)
    (hp : M ≤ 4 * p) :
    ∃ d m, Parameters M k p d m ∧
      100 * d * m ^ 2 * k ^ 5 ≤ (4004 ^ 5 : ℕ) * M ^ 3 := by
  let t := 200 * M / k ^ 2 + 1
  have ht : 0 < t := Nat.succ_pos _
  have hkk : 0 < k ^ 2 := by positivity
  have hlo : 200 * M < t * k ^ 2 := by
    rw [← Nat.div_lt_iff_lt_mul hkk]
    exact Nat.lt_succ_self _
  have hhi : t * k ^ 2 ≤ 201 * M := by
    unfold t
    rw [add_mul, one_mul]
    have := Nat.div_mul_le_self (200 * M) (k ^ 2)
    omega
  refine ⟨k * t, 4 * t, ⟨by omega, by omega, ?_, ?_, ?_, ?_⟩, ?_⟩
  · nlinarith only [Nat.mul_lt_mul_of_pos_right hlo ht, Nat.zero_le (M * t)]
  · have he : 2 * k < (k - 1) * 4 := by omega
    linarith only [Nat.mul_lt_mul_of_pos_right he ht]
  · apply lt_of_mul_lt_mul_right _ (Nat.zero_le k)
    have hpos : 0 < p := by omega
    linarith only [hhi, hp, Nat.mul_le_mul_left p hk, hpos]
  · have he : k ≤ 2 * (k - 2) := by omega
    linarith only [hlo, Nat.mul_le_mul_right (k * t) he, Nat.zero_le M]
  · calc
      _ = 1600 * (t * k ^ 2) ^ 3 := by ring
      _ ≤ 1600 * (201 * M) ^ 3 := by gcongr
      _ ≤ _ := by nlinarith only [Nat.zero_le (M ^ 3)]

private lemma twice_choose (n : ℕ) : 2 * (n + 2).choose 2 = (n + 2) * (n + 1) := by
  rw [Nat.choose_two_right, show n + 2 - 1 = n + 1 by omega]
  apply Nat.mul_div_cancel'
  rcases Nat.even_or_odd n with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · exact ⟨(t + 1) * (2 * t + 1), by ring⟩
  · exact ⟨(2 * t + 3) * (t + 1), by ring⟩

variable {M k p d m : ℕ}

private lemma Parameters.first (h : Parameters M k p d m) :
    M * m * (m + 2 * m).choose 2 < (d + 2).choose 2 * (m + 2).choose 2 := by
  have hc : (m + 2 * m).choose 2 ≤ 9 * m ^ 2 := by
    rw [Nat.choose_two_right]
    apply (Nat.div_le_self _ _).trans
    exact (Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans (by ring_nf; exact le_rfl)
  have hd : 20 * M * m < (d + 2).choose 2 := by
    nlinarith only [twice_choose d, h.dim, Nat.zero_le d]
  have hm : m ^ 2 ≤ 2 * (m + 2).choose 2 := by
    nlinarith only [twice_choose m, Nat.zero_le m]
  have hpos : 0 < (m + 2).choose 2 := by nlinarith [h.pos]
  calc
    _ ≤ M * m * (9 * (2 * (m + 2).choose 2)) :=
      Nat.mul_le_mul_left _ (hc.trans (Nat.mul_le_mul_left _ hm))
    _ = 18 * M * m * (m + 2).choose 2 := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_right (by linarith [Nat.zero_le (M * m)]) hpos

private lemma Parameters.second (h : Parameters M k p d m) {s N : ℕ} (hN : N ≤ M)
    (hs : 1 ≤ s) (hsm : s ≤ m) :
    N * m * (s * (3 * m)) <
      (d + 2).choose 2 * ((m + 2).choose 2 - (m - s + 2).choose 2) := by
  let D := (m + 2).choose 2 - (m - s + 2).choose 2
  have hD : s * m ≤ 2 * D := by
    have he : m = (m - s) + s := by omega
    have hc : (m + 2).choose 2 ≤ D + (m - s + 2).choose 2 := by unfold D; omega
    nlinarith only [hc, twice_choose m, twice_choose (m - s),
      congrArg (fun x => x * x) he, congrArg (fun x => s * x) he,
      he, Nat.zero_le s, Nat.zero_le ((m - s) * s)]
  have hpos : 0 < D := by nlinarith [h.pos]
  have hd : 6 * N * m < (d + 2).choose 2 := by
    nlinarith only [twice_choose d, h.dim, Nat.zero_le d, Nat.zero_le (M * m),
      Nat.mul_le_mul_right m hN]
  calc
    _ = 3 * N * m * (s * m) := by ring
    _ ≤ 3 * N * m * (2 * D) := Nat.mul_le_mul_left _ hD
    _ = 6 * N * m * D := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_right hd hpos

open MvPolynomial
open scoped nonZeroDivisors

noncomputable section

variable {K : Type} [Field K]

private abbrev Four (K : Type) [Field K] := MvPolynomial Var4 K
private abbrev Three (K : Type) [Field K] := MvPolynomial (Fin 3) K
private abbrev Chart (K : Type) [Field K] := Three (RatFunc K)

private def toRat3 : Four K →+* Chart K :=
  eval₂Hom (C.comp RatFunc.C) fun
    | .X => C RatFunc.X
    | .Y => X 0
    | .b => X 1
    | .c => X 2

private lemma xne (c : K) : RatFunc.X - RatFunc.C c ≠ 0 := by
  rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub]
  exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (Polynomial.X_sub_C_ne_zero c)

private lemma rat_inj : Function.Injective (toRat3 (K := K)) := by
  let B := FractionRing (Four K)
  let j := algebraMap (Four K) B
  let f := j.comp (Polynomial.aeval (R := K) (X Var4.X : Four K)).toRingHom
  have hf : Function.Injective f :=
    (IsFractionRing.injective _ B).comp
      (transcendental_iff_injective.mp (MvPolynomial.transcendental_X K Var4.X))
  let l : RatFunc K →+* B := IsFractionRing.lift hf
  let g := eval₂Hom l ![j (X .Y), j (X .b), j (X .c)]
  have he : g.comp toRat3 = j := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, toRat3, eval₂Hom_C, g, ← RatFunc.algebraMap_C,
        l, IsFractionRing.lift_algebraMap, f]
      change j (Polynomial.aeval (R := K) (X Var4.X) (Polynomial.C a)) = _
      rw [Polynomial.aeval_C]
      rfl
    · intro i
      cases i <;> simp [g, toRat3, ← RatFunc.algebraMap_X, l,
        IsFractionRing.lift_algebraMap, f]
  have hi : Function.Injective (g.comp toRat3) := by rw [he]; exact IsFractionRing.injective _ B
  exact fun _ _ h => hi (congrArg g h)

private lemma clear_den (P : Chart K) :
    ∃ D F : Four K, IsUnit (toRat3 D) ∧ toRat3 D * P = toRat3 F := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    let f := Polynomial.aeval (R := K) (X Var4.X : Four K)
    have he : toRat3.comp f.toRingHom = C.comp (algebraMap (Polynomial K) (RatFunc K)) := by
      ext <;> simp [f, toRat3]
    induction a using RatFunc.induction_on with
    | _ r s hs =>
      refine ⟨f s, f r, ?_, ?_⟩
      · change IsUnit ((toRat3.comp f.toRingHom) s)
        rw [he, RingHom.comp_apply]
        exact (isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _
          (IsFractionRing.injective _ _)).mpr hs)).map _
      · change (toRat3.comp f.toRingHom) s * _ = (toRat3.comp f.toRingHom) r
        rw [he, RingHom.comp_apply, RingHom.comp_apply, ← map_mul, mul_div_cancel₀]
        exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hs
  | add P Q hP hQ =>
    obtain ⟨D, F, hD, hF⟩ := hP
    obtain ⟨E, G, hE, hG⟩ := hQ
    refine ⟨D * E, E * F + D * G, by rw [map_mul]; exact hD.mul hE, ?_⟩
    rw [map_add, map_mul, map_mul, map_mul, ← hF, ← hG]
    ring
  | mul_X P i h =>
    obtain ⟨D, F, hD, hF⟩ := h
    refine ⟨D, F * X (![Var4.Y, .b, .c] i), hD, ?_⟩
    rw [← mul_assoc, hF, map_mul]
    fin_cases i <;> simp [toRat3]

private lemma rat_dvd {H : Four K} (hh : Prime H) (hu : ¬ IsUnit (toRat3 H))
    (P : Four K) : toRat3 H ∣ toRat3 P ↔ H ∣ P := by
  refine ⟨?_, fun h => map_dvd _ h⟩
  rintro ⟨Q, hQ⟩
  obtain ⟨D, F, hD, hF⟩ := clear_den Q
  have he : D * P = H * F := rat_inj (by rw [map_mul, map_mul, hQ, ← hF]; ring)
  exact (hh.dvd_or_dvd (he ▸ dvd_mul_right H F : H ∣ D * P)).resolve_left
    (fun h => hu (isUnit_of_dvd_unit (map_dvd _ h) hD))

private lemma rat_prime {H : Four K} (hh : Prime H) (hu : ¬ IsUnit (toRat3 H)) :
    Prime (toRat3 H) := by
  refine ⟨(map_ne_zero_iff _ rat_inj).mpr hh.ne_zero, hu, ?_⟩
  intro A B h
  obtain ⟨D, F, hD, hF⟩ := clear_den A
  obtain ⟨E, G, hE, hG⟩ := clear_den B
  have hh' : H ∣ F * G := by
    rw [← rat_dvd hh hu, map_mul, ← hF, ← hG, mul_mul_mul_comm]
    exact dvd_mul_of_dvd_right h _
  rcases hh.dvd_or_dvd hh' with h | h
  · left
    apply dvd_trans (b := toRat3 D * A)
    · rwa [hF, rat_dvd hh hu]
    · simpa using mul_dvd_mul (hD.dvd : toRat3 D ∣ 1) (dvd_refl A)
  · right
    apply dvd_trans (b := toRat3 E * B)
    · rwa [hG, rat_dvd hh hu]
    · simpa using mul_dvd_mul (hE.dvd : toRat3 E ∣ 1) (dvd_refl B)

private lemma rat_degrees (P : Four K) :
    degY3 (toRat3 P) ≤ degY4 P ∧ degBC3 (toRat3 P) ≤ degBC P := by
  have hs (n) (hn : n ∈ (toRat3 P).support) :
      n 0 ≤ degY4 P ∧ n 1 + n 2 ≤ degBC P := by
    rw [P.as_sum, map_sum] at hn
    obtain ⟨r, hr, hnr⟩ := Finset.mem_biUnion.mp (support_sum hn)
    let t : Fin 3 →₀ ℕ := Finsupp.single 0 (r .Y) + Finsupp.single 1 (r .b) +
      Finsupp.single 2 (r .c)
    have he : toRat3 (monomial r (P.coeff r)) =
        monomial t (RatFunc.C (P.coeff r) * RatFunc.X ^ r .X) := by
      have hv : (Finset.univ : Finset Var4) = {.X, .Y, .b, .c} := rfl
      rw [monomial_eq, monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _), hv, Fin.prod_univ_three]
      simp [toRat3, t]
      ring
    rw [he] at hnr
    have hn' : n = t := Finset.mem_singleton.mp (support_monomial_subset hnr)
    subst n
    have hy := Finset.le_sup (f := fun r : Var4 →₀ ℕ => r .Y) hr
    have hb := Finset.le_sup (f := fun r : Var4 →₀ ℕ => r .b + r .c) hr
    simpa [t, Finsupp.single_apply, degY4, degreeOf_eq_sup, degBC] using And.intro hy hb
  rw [degY3, degreeOf_eq_sup, degBC3]
  exact ⟨Finset.sup_le fun n hn => (hs n hn).1, Finset.sup_le fun n hn => (hs n hn).2⟩

private def pt (t : K × K × K) : Fin 3 → RatFunc K :=
  ![RatFunc.C t.1 + RatFunc.C t.2.1 / (RatFunc.X - RatFunc.C t.2.2),
    RatFunc.C t.2.1, RatFunc.C t.2.2]

private lemma pt_inj : Function.Injective (pt (K := K)) := by
  rintro ⟨a,b,c⟩ ⟨r,s,t⟩ h
  have hb : b = s := RatFunc.C_injective (congrFun h 1)
  have hc : c = t := RatFunc.C_injective (congrFun h 2)
  subst s t
  have ha : RatFunc.C a + RatFunc.C b / (RatFunc.X - RatFunc.C c) =
      RatFunc.C r + RatFunc.C b / (RatFunc.X - RatFunc.C c) := congrFun h 0
  exact congrArg (fun u => (u,b,c)) (RatFunc.C_injective (add_right_cancel ha))

private def atGraph (t : K × K × K) : Four K →+* RatFunc K :=
  (eval (pt t)).comp toRat3

private lemma graph_iff {P : Four K} (hP : degXY P ≤ d) (t : K × K × K) :
    graphPoly P d t.1 t.2.1 t.2.2 = 0 ↔ atGraph t P = 0 := by
  let j := algebraMap (Polynomial K) (RatFunc K)
  have he : j (graphPoly P d t.1 t.2.1 t.2.2) =
      atGraph t P * (RatFunc.X - RatFunc.C t.2.2) ^ d := by
    rw [graphPoly, map_sum]
    conv_rhs => rw [P.as_sum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hy : r .Y ≤ d :=
      (Nat.le_add_left _ _).trans ((Finset.le_sup
        (f := fun r : Var4 →₀ ℕ => r .X + r .Y) hr).trans hP)
    have hv : (Finset.univ : Finset Var4) = {.X, .Y, .b, .c} := rfl
    rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), hv]
    suffices RatFunc.C (P.coeff r) * RatFunc.C t.2.1 ^ r .b * RatFunc.C t.2.2 ^ r .c *
        RatFunc.X ^ r .X *
        (RatFunc.C t.1 * (RatFunc.X - RatFunc.C t.2.2) + RatFunc.C t.2.1) ^ r .Y *
        (RatFunc.X - RatFunc.C t.2.2) ^ (d - r .Y) =
        RatFunc.C (P.coeff r) * (RatFunc.X ^ r .X *
          ((RatFunc.C t.1 + RatFunc.C t.2.1 / (RatFunc.X - RatFunc.C t.2.2)) ^ r .Y *
          (RatFunc.C t.2.1 ^ r .b * RatFunc.C t.2.2 ^ r .c))) *
          (RatFunc.X - RatFunc.C t.2.2) ^ d by
      simpa [atGraph, toRat3, pt, j, mul_assoc] using this
    have hn := xne t.2.2
    have he : RatFunc.C t.1 * (RatFunc.X - RatFunc.C t.2.2) + RatFunc.C t.2.1 =
        (RatFunc.C t.1 + RatFunc.C t.2.1 / (RatFunc.X - RatFunc.C t.2.2)) *
          (RatFunc.X - RatFunc.C t.2.2) := by rw [add_mul, div_mul_cancel₀ _ hn]
    rw [he, mul_pow]
    conv_rhs => rw [← Nat.add_sub_of_le hy, pow_add]
    ring
  rw [← map_eq_zero_iff j (IsFractionRing.injective _ _), he, mul_eq_zero,
    or_iff_left (pow_ne_zero _ (xne _))]

variable {A B : Type} [Field A] [Field B] [Algebra K A] [Algebra K B]

private def along (a b c : A) : Four K →+* RatFunc A :=
  eval₂Hom (RatFunc.C.comp (algebraMap K A)) fun
    | .X => RatFunc.X
    | .Y => RatFunc.C a + RatFunc.C b / (RatFunc.X - RatFunc.C c)
    | .b => RatFunc.C b
    | .c => RatFunc.C c

private lemma along_self (t : K × K × K) :
    along t.1 t.2.1 t.2.2 = atGraph t := by
  apply MvPolynomial.ringHom_ext
  · intro a; simp [along, atGraph, toRat3]
  · intro i; cases i <;> simp [along, atGraph, toRat3, pt]

private lemma shift_map (i : A →+* B) (x : B) :
    ∃ l : RatFunc A →+* FractionRing (PowerSeries B),
      l RatFunc.X = algebraMap _ _ (PowerSeries.C x + PowerSeries.X) ∧
      ∀ a, l (RatFunc.C a) = algebraMap _ _ (PowerSeries.C (i a)) := by
  let j := algebraMap (PowerSeries B) (FractionRing (PowerSeries B))
  let f := j.comp (Polynomial.coeToPowerSeries.ringHom.comp
    ((Polynomial.taylorAlgHom x).toRingHom.comp (Polynomial.mapRingHom i)))
  have hf : Function.Injective f :=
    (IsFractionRing.injective _ _).comp ((Polynomial.coe_injective B).comp
      ((Polynomial.taylor_injective x).comp (Polynomial.map_injective i i.injective)))
  refine ⟨IsFractionRing.lift hf, ?_, ?_⟩
  · rw [← RatFunc.algebraMap_X, IsFractionRing.lift_algebraMap]
    change j (Polynomial.taylor x (Polynomial.X.map i)) = _
    simp [j, add_comm]
  · intro a
    rw [← RatFunc.algebraMap_C, IsFractionRing.lift_algebraMap]
    change j (Polynomial.taylor x ((Polynomial.C a).map i)) = _
    simp [j]

private lemma trajectory_iff (i : A →ₐ[K] B) (x y : B) (a b c : A)
    (u : Bˣ) (hu : x - i c = u) (hy : y = i a + i b / (x - i c)) (P : Four K) :
    trajHom x y (i b) (i c) u P = 0 ↔ along a b c P = 0 := by
  obtain ⟨l, lx, lc⟩ := shift_map i.toRingHom x
  let j := algebraMap (PowerSeries B) (FractionRing (PowerSeries B))
  have he : j.comp (trajHom (K := K) x y (i b) (i c) u).toRingHom =
      l.comp (along a b c) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [trajHom, along, lc, j, PowerSeries.algebraMap_apply]
    · intro v
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        along, eval₂Hom_X', trajHom, aeval_X]
      cases v with
      | X => exact lx.symm
      | b => exact (lc b).symm
      | c => exact (lc c).symm
      | Y =>
        change j (trajSeriesY y (i b) u) =
          l (RatFunc.C a + RatFunc.C b / (RatFunc.X - RatFunc.C c))
        rw [map_add, map_div₀, ← sub_eq_iff_eq_add', eq_div_iff
          ((map_ne_zero_iff _ l.injective).mpr (xne c)), map_sub, lx, lc, lc, lc]
        change (j _ - j (PowerSeries.C (i a))) *
          (j _ - j (PowerSeries.C (i c))) = j (PowerSeries.C (i b))
        rw [← map_sub, ← map_sub, ← map_mul]
        apply congrArg j
        have he : PowerSeries.C x + PowerSeries.X - PowerSeries.C (i c) =
            PowerSeries.C (u : B) + PowerSeries.X := by rw [← hu, map_sub]; ring
        rw [he]
        have hr := trajSeriesY_linear_rel y (i b) u
        rw [hy, hu, div_eq_mul_inv, ← Units.val_inv_eq_inv_val, map_add] at hr
        have hb : PowerSeries.C (i b * (↑u⁻¹ : B)) * PowerSeries.C (u : B) =
            PowerSeries.C (i b) := by rw [← map_mul, mul_assoc, Units.inv_mul, mul_one]
        rw [hy, hu, div_eq_mul_inv, ← Units.val_inv_eq_inv_val]
        linear_combination hr + hb
  rw [← map_eq_zero_iff j (IsFractionRing.injective _ _),
    ← map_eq_zero_iff l l.injective (x := along a b c P)]
  exact iff_of_eq (congrArg (fun f : Four K →+* FractionRing (PowerSeries B) => f P = 0) he)

private lemma deriv_graph {t : K × K × K} {F : Four K} (hf : atGraph t F = 0) (j : ℕ) :
    atGraph t (trajDeriv F j) = 0 := by
  let i := Algebra.ofId K (RatFunc K)
  let u := Units.mk0 _ (xne t.2.2)
  let y := i t.1 + i t.2.1 / (RatFunc.X - i t.2.2)
  have hz := (trajectory_iff i RatFunc.X y t.1 t.2.1 t.2.2 u rfl rfl F).mpr
    (by rwa [along_self])
  have he := constantCoeff_trajHom_trajDeriv RatFunc.X y (i t.2.1) (i t.2.2) u rfl F j
  rw [hz, map_zero, mul_zero, mul_zero] at he
  have hh : atGraph t = (aeval (R := K) (fun
      | Var4.X => RatFunc.X | .Y => y | .b => i t.2.1 | .c => i t.2.2)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [atGraph, toRat3]
    · intro v; cases v <;> simp [atGraph, toRat3, pt, i, y]
  rw [hh]
  exact he

private lemma drop_dimension {R S : Type} [CommRing R] [IsDomain R] [CommRing S]
    [IsDomain S] [Algebra K R] [Algebra K S] [Algebra.FiniteType K R]
    (f : R →ₐ[K] S) (hs : Function.Surjective f) (hn : ¬ Function.Injective f) :
    Algebra.trdeg K S + 1 ≤ Algebra.trdeg K R := by
  apply Cardinal.add_one_le_of_lt
  by_contra! h
  obtain ⟨s, hs'⟩ := exists_isTranscendenceBasis K S
  choose y hy using fun i : s => hs i.val
  have hi : AlgebraicIndependent K (f ∘ y) := by
    rw [show f ∘ y = (Subtype.val : s → S) from funext hy]
    exact hs'.1
  rw [← hs'.cardinalMk_eq_trdeg] at h
  have ht := (AlgebraicIndependent.of_comp f hi).isTranscendenceBasis_of_trdeg_le
    trdeg_lt_aleph0_of_finiteType h
  apply hn
  refine (injective_iff_map_eq_zero f).mpr fun r hr => ?_
  by_contra hne
  obtain ⟨a, ha, hd⟩ := (ht.isAlgebraic.isAlgebraic r).exists_ne_zero_dvd
    (mem_nonZeroDivisors_of_ne_zero hne)
  have haz : f a.val = 0 := by
    have := map_dvd f hd
    rw [hr, zero_dvd_iff] at this
    exact this
  have hm : a.val ∈ (aeval (R := K) y).range := by
    rw [← Algebra.adjoin_range_eq_range_aeval]
    exact a.property
  obtain ⟨P, hP⟩ := hm
  change aeval y P = a.val at hP
  have he : f.comp (aeval y) = aeval (f ∘ y) := by ext; simp
  have hp : P = 0 := by
    apply (algebraicIndependent_iff_injective_aeval.mp hi)
    rw [map_zero, ← he, AlgHom.comp_apply, hP, haz]
  exact ha (Subtype.ext (hP.symm.trans (by rw [hp, map_zero]; rfl)))

private lemma frac_dim {R : Type} [CommRing R] [IsDomain R] [Algebra K R]
    (F : Type) [Field F] [Algebra K F] [Algebra R F] [IsScalarTower K R F]
    [IsFractionRing R F] : Algebra.trdeg K F = Algebra.trdeg K R := by
  rw [← trdeg_add_eq K R, trdeg_eq_zero_iff.mpr (IsLocalization.isAlgebraic F R⁰), add_zero]

private lemma component_dim {H D : Three K} (hh : Prime H) (hd : ¬ H ∣ D)
    (J : Ideal (Three K)) [J.IsPrime] (hj : Ideal.span {H, D} ≤ J) :
    Algebra.trdeg K (Frac3 J) ≤ 1 := by
  let I : Ideal (Three K) := Ideal.span {H}
  have : I.IsPrime := (Ideal.span_singleton_prime hh.ne_zero).mpr hh
  have h₁ := drop_dimension (Ideal.Quotient.mkₐ K I) (Ideal.Quotient.mkₐ_surjective _ _)
    (fun hi => hh.ne_zero (hi (by
      rw [map_zero]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp)))))
  have hIJ : I ≤ J := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
    (hj (Ideal.subset_span (by simp))))
  have h₂ := drop_dimension (Ideal.Quotient.factorₐ K hIJ)
    (Ideal.Quotient.factor_surjective hIJ) (by
      intro hin
      apply hd
      rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
      apply hin
      rw [map_zero]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (hj (Ideal.subset_span (by simp))))
  rw [frac_dim (R := Three K ⧸ J)]
  have h₃ : Algebra.trdeg K (Three K) = 1 + 1 + 1 := by
    simp [Three, MvPolynomial.trdeg_of_isDomain]
    norm_num
  rw [h₃] at h₁
  exact Cardinal.add_one_le_add_one_iff.mp
    (h₂.trans (Cardinal.add_one_le_add_one_iff.mp h₁))

private lemma point_height (v : Fin 3 → K) : 3 ≤ (RingHom.ker (eval v)).height := by
  let f : Three K →ₐ[K] Three K := aeval ![C (v 0), X 1, X 2]
  let g : Three K →ₐ[K] Three K := aeval ![C (v 0), C (v 1), X 2]
  have hfg : g.comp f = g := by ext i; fin_cases i <;> simp [f, g]
  have hgv : (eval v).comp g.toRingHom = eval v := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [g]
    · intro i; fin_cases i <;> simp [g]
  have hn (i : Fin 3) : (X i : Three K) - C (v i) ≠ 0 := by
    intro he
    have := congrArg (eval (fun _ => v i + 1)) he
    simp at this
  have h₁ : (⊥ : Ideal (Three K)) < RingHom.ker f := by
    refine lt_of_le_of_ne bot_le fun he => hn 0 ?_
    rw [← Ideal.mem_bot, he, RingHom.mem_ker]
    simp [f]
  have h₂ : RingHom.ker f < RingHom.ker g := by
    refine lt_of_le_of_ne (fun r hr => ?_) (fun he => hn 1 ?_)
    · rw [RingHom.mem_ker, ← hfg, AlgHom.comp_apply, RingHom.mem_ker.mp hr, map_zero]
    · have hm : X 1 - C (v 1) ∈ RingHom.ker g := by simp [RingHom.mem_ker, g]
      rw [← he, RingHom.mem_ker] at hm
      simpa [f] using hm
  have h₃ : RingHom.ker g < RingHom.ker (eval v) := by
    refine lt_of_le_of_ne (fun r hr => ?_) (fun he => hn 2 ?_)
    · rw [RingHom.mem_ker, ← hgv, RingHom.comp_apply]
      change eval v (g r) = 0
      rw [RingHom.mem_ker.mp hr, map_zero]
    · have hm : X 2 - C (v 2) ∈ RingHom.ker (eval v) := by simp [RingHom.mem_ker]
      rw [← he, RingHom.mem_ker] at hm
      simpa [g] using hm
  have : (RingHom.ker f).IsPrime := RingHom.ker_isPrime _
  have : (RingHom.ker g).IsPrime := RingHom.ker_isPrime _
  have : (RingHom.ker (eval v)).IsPrime := RingHom.ker_isPrime _
  have h := Ideal.height_add_one_le_of_lt_of_isPrime h₁
  have h' := Ideal.height_add_one_le_of_lt_of_isPrime h₂
  have h'' := Ideal.height_add_one_le_of_lt_of_isPrime h₃
  exact le_trans (by norm_num : (3 : ℕ∞) ≤ 0 + 1 + 1 + 1)
    ((add_le_add_left ((add_le_add_left
      ((add_le_add_left (bot_le : 0 ≤ (⊥ : Ideal (Three K)).height) _).trans h)
      _).trans h') _).trans h'')

attribute [local instance] paramAlgebra paramTower

private lemma dim_rat (K : Type) [Field K] : Algebra.trdeg K (RatFunc K) = 1 := by
  rw [frac_dim (R := Polynomial K), Polynomial.trdeg_of_isDomain]

private lemma const_dim [IsAlgClosed K] (q : Ideal (Three K)) [q.IsPrime]
    {H D : Chart K} (hj : constCurvePrime q ∈ (Ideal.span {H, D}).minimalPrimes)
    (hd : Algebra.trdeg (RatFunc K) (Frac3 (constCurvePrime q)) ≤ 1) :
    Algebra.trdeg K (Frac3 q) = 1 := by
  let g := aeval (R := RatFunc K) (constCurveCoords q)
  have ht : Generates (RatFunc K) (fun i => g (X i)) := by
    simp only [g, aeval_X]
    exact chart_generates q
  have h := model_trdeg _ hd g (chart_kernel q) ht
  have hle : Algebra.trdeg K (Frac3 q) ≤ 1 := by
    apply Cardinal.add_one_le_add_one_iff.mp
    rw [← dim_rat (Frac3 q), trdeg_add_eq, ← trdeg_add_eq K (RatFunc K), dim_rat K,
      dim_rat (Frac3 q)]
    exact add_le_add_right h _
  refine hle.eq_or_lt.resolve_right fun hl => ?_
  have hz := trdeg_eq_zero_iff.mp (Cardinal.lt_one_iff.mp hl)
  choose v hv using fun i => constant_of_algebraic (hz.isAlgebraic (genericPoint q (X i)))
  let t : K × K × K := (v 0, v 1 + v 0 * v 2, v 2)
  have he : constCurvePrime q = RingHom.ker (eval (pt t)) := by
    let l := (extendConstants K (Frac3 q)).toRingHom
    have hc (x : K) : l (RatFunc.C x) = RatFunc.C (algebraMap K (Frac3 q) x) :=
      (extendConstants K (Frac3 q)).commutes x
    have hx : l RatFunc.X = RatFunc.X := extendConstants_X
    have hg : eval₂Hom l (constCurveCoords q) = l.comp (eval (pt t)) := by
      apply MvPolynomial.ringHom_ext
      · intro a; simp
      · intro i
        fin_cases i <;> simp [constCurveCoords, pt, t, ← hv, hc, hx]
        field_simp [xne]
        ring
    ext r
    change eval₂Hom l (constCurveCoords q) r = 0 ↔ eval (pt t) r = 0
    rw [hg, RingHom.comp_apply, map_eq_zero_iff _ l.injective]
  have hu := Ideal.height_le_ncard_of_mem_minimalPrimes_span (by simp) hj
  have hn : ({H, D} : Set (Chart K)).ncard ≤ 2 := by
    simpa using Set.ncard_insert_le H {D}
  have hb : (constCurvePrime q).height ≤ 2 := hu.trans (by exact_mod_cast hn)
  rw [he] at hb
  exact (by norm_num : ¬ (3 : ℕ∞) ≤ 2) ((point_height _).trans hb)

open IsLocalRing

private lemma nilpotent_length {R : Type} [CommRing R] [IsNoetherianRing R]
    {I J : Ideal R} [J.IsPrime] (hj : J ∈ I.minimalPrimes) (f : R) (hf : f ∈ J)
    (n : ℕ) (hn : Module.length (Localization.AtPrime J)
      (Localization.AtPrime J ⧸ I.map (algebraMap _ (Localization.AtPrime J))) = n) :
    ∃ r ∉ J, r * f ^ n ∈ I := by
  let S := Localization.AtPrime J
  let j := algebraMap R S
  let L := I.map j
  have hm : L ≤ maximalIdeal S := by
    rw [show L = I.map (algebraMap _ S) from rfl, Ideal.map_le_iff_le_comap,
      ← Ideal.under_def, IsLocalization.AtPrime.under_maximalIdeal S J]
    exact hj.1.2
  have hf' : j f ∈ maximalIdeal S := by
    change f ∈ (maximalIdeal S).under R
    rwa [IsLocalization.AtPrime.under_maximalIdeal S J]
  have : Nontrivial (S ⧸ L) :=
    Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top Ideal.IsPrime.ne_top' hm)
  have : IsLocalRing (S ⧸ L) := .of_surjective' _ Ideal.Quotient.mk_surjective
  have hx : Ideal.Quotient.mk L (j f) ∈ maximalIdeal (S ⧸ L) := by
    rw [mem_maximalIdeal, mem_nonunits_iff]
    intro h
    have hz := h.map (Ideal.Quotient.factor hm)
    change IsUnit (Ideal.Quotient.mk (maximalIdeal S) (j f)) at hz
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hf'] at hz
    exact not_isUnit_zero hz
  have he : Ideal.Quotient.mk L (j f) ^ n = 0 := by
    by_contra hne
    have hle := length_ge_succ_of_pow_ne_zero hx hne
    change Module.length S (S ⧸ L) = n at hn
    rw [Module.length_eq_of_surjective (R := S ⧸ L) Ideal.Quotient.mk_surjective] at hn
    rw [hn] at hle
    exact (Nat.not_succ_le_self n) (by exact_mod_cast hle)
  rw [← map_pow, ← map_pow, Ideal.Quotient.eq_zero_iff_mem] at he
  exact (IsLocalization.algebraMap_mem_map_algebraMap_iff J.primeCompl S I _).mp he

private lemma cleared_length {F G f : Four K} {J : Ideal (Chart K)} [J.IsPrime]
    (hj : J ∈ (Ideal.span {toRat3 F, toRat3 G}).minimalPrimes) (hf : toRat3 f ∈ J) :
    let n := localLen (Ideal.span {toRat3 F, toRat3 G}) J
    ∃ r a b : Four K, toRat3 r ∉ J ∧ r * f ^ n = a * F + b * G := by
  intro n
  obtain ⟨r, hr, he⟩ := nilpotent_length hj _ hf n
    (ENat.natCast_toNat (localLen_ne_top_of_mem_minimalPrimes hj)).symm
  obtain ⟨a,b,hab⟩ := Ideal.mem_span_pair.mp he
  obtain ⟨R,T,hR,hT⟩ := clear_den r
  obtain ⟨A,U,hA,hU⟩ := clear_den a
  obtain ⟨B,V,hB,hV⟩ := clear_den b
  refine ⟨A * B * T, R * B * U, R * A * V, ?_, rat_inj ?_⟩
  · rw [map_mul, map_mul, ← hT, ← mul_assoc]
    intro hm
    exact hr ((Ideal.IsPrime.mem_or_mem ‹J.IsPrime› hm).resolve_left
      (fun h => Ideal.IsPrime.ne_top' (J.eq_top_of_isUnit_mem h ((hA.mul hB).mul hR))))
  · simp only [map_mul, map_pow, map_add, ← hT, ← hU, ← hV]
    linear_combination -(toRat3 A * toRat3 B * toRat3 R) * hab

private def ev4 (x y b c : A) : Four K →ₐ[K] A :=
  aeval fun | .X => x | .Y => y | .b => b | .c => c

private lemma coeff_test [CharP K p] (x y b c : A) (u : Aˣ) (hu : x - c = u)
    (F : Four K) {n : ℕ} (hn : n < p) :
    ev4 x y b c (trajDeriv F n) = 0 ↔ PowerSeries.coeff n (trajHom x y b c u F) = 0 := by
  have hf : (n.factorial : K) ≠ 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.factorial_succ, Nat.cast_mul]
      exact mul_ne_zero (fun h => (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) hn)
        ((CharP.cast_eq_zero_iff K p _).mp h)) (ih (by omega))
  have ha : (n.factorial : A) ≠ 0 := by
    rw [← map_natCast (algebraMap K A)]
    exact (map_ne_zero_iff _ (algebraMap K A).injective).mpr hf
  have he : ev4 x y b c (trajDeriv F n) = (u : A) ^ (2 * n) *
      ((n.factorial : A) * PowerSeries.coeff n (trajHom x y b c u F)) :=
    constantCoeff_trajHom_trajDeriv x y b c u hu F n
  rw [he]
  simp [ha, u.ne_zero]

private lemma next_deriv (x y b c : A) (F : Four K) (n : ℕ)
    (h : ev4 x y b c (trajDeriv F n) = 0) :
    ev4 x y b c (trajDeriv F (n + 1)) = ev4 x y b c (trajDeriv (trajDeriv F n) 1) := by
  rw [trajDeriv, trajDeriv]
  simp [trajDeriv, h]

private lemma stable_trajectory [CharP K p] (x y b c : A) (u : Aˣ) (hu : x - c = u)
    {H : Four K} (hH : degXY H ≤ d) (hp : 2 * d < p)
    (h : H ∣ trajDeriv H 1) (hz : ev4 x y b c H = 0) : trajHom x y b c u H = 0 := by
  have hd (n : ℕ) : H ∣ trajDeriv H n := by
    induction n with
    | zero => exact dvd_refl _
    | succ n ih =>
      obtain ⟨Q, hQ⟩ := ih
      rw [trajDeriv, hQ]
      apply dvd_sub
      · obtain ⟨R, hR⟩ := h
        refine ⟨R * Q + (X .X - X .c) ^ 2 * pderiv .X Q - X .b * pderiv .Y Q, ?_⟩
        simp only [Derivation.leibniz, smul_eq_mul]
        simp [trajDeriv] at hR
        linear_combination Q * hR
      · exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  by_contra hne
  obtain ⟨n,hn,hno⟩ := exists_coeff_trajHom_ne_zero_le x y b c u hu hH hne
  apply hno
  rw [← coeff_test _ _ _ _ _ hu _ (hn.trans_lt hp)]
  exact zero_dvd_iff.mp (hz ▸ map_dvd (ev4 x y b c) (hd n))

private lemma order_length [CharP K p] {F G : Four K} {J : Ideal (Chart K)} [J.IsPrime]
    (hj : J ∈ (Ideal.span {toRat3 F, toRat3 G}).minimalPrimes)
    (x y b c : A) (u : Aˣ) (hu : x - c = u)
    (hk : ∀ P : Four K, toRat3 P ∈ J ↔ ev4 x y b c P = 0)
    {n : ℕ} (hn : n + 1 < p)
    (hF : ∀ i < n + 1, PowerSeries.coeff i (trajHom x y b c u F) = 0)
    (hG : ∀ i < n + 1, PowerSeries.coeff i (trajHom x y b c u G) = 0)
    (hne : PowerSeries.coeff (n + 1) (trajHom x y b c u F) ≠ 0 ∨
      PowerSeries.coeff (n + 1) (trajHom x y b c u G) ≠ 0) :
    n + 1 ≤ localLen (Ideal.span {toRat3 F, toRat3 G}) J := by
  let τ := trajHom (K := K) x y b c u
  have ho (P : Four K) (hz : PowerSeries.coeff n (τ P) = 0)
      (hpos : PowerSeries.coeff (n + 1) (τ P) ≠ 0) :
      ∃ f : Four K, toRat3 f ∈ J ∧ (τ f).order = 1 := by
    have he := (coeff_test x y b c u hu P (show n < p by omega)).mpr hz
    refine ⟨trajDeriv P n, (hk _).mpr he, ?_⟩
    rw [← Nat.cast_one (R := ℕ∞), PowerSeries.order_eq_nat]
    constructor
    · intro h
      apply hpos
      rw [← coeff_test _ _ _ _ _ hu _ hn, next_deriv _ _ _ _ _ _ he]
      exact (coeff_test _ _ _ _ _ hu _ (by omega : 1 < p)).mpr h
    · intro i hi
      obtain rfl : i = 0 := by omega
      rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_trajHom]
      exact he
  obtain ⟨f,hf,hfo⟩ := hne.elim
    (ho F (hF n (Nat.lt_succ_self n))) (ho G (hG n (Nat.lt_succ_self n)))
  obtain ⟨r,a,b',hr,he⟩ := cleared_length hj hf
  have hr0 : (τ r).order = 0 := by
    rw [← Nat.cast_zero (R := ℕ∞), PowerSeries.order_eq_nat]
    refine ⟨?_, by simp⟩
    rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_trajHom]
    exact mt (hk r).mpr hr
  have hl (P : Four K) (h : ∀ i < n + 1, PowerSeries.coeff i (τ P) = 0) :
      ((n + 1 : ℕ) : ℕ∞) ≤ (τ P).order :=
    PowerSeries.le_order _ _ fun i hi => h i (by exact_mod_cast hi)
  have hs := (le_min
    ((hl F hF).trans (le_add_self : (τ F).order ≤ (τ a).order + (τ F).order))
    ((hl G hG).trans (le_add_self : (τ G).order ≤ (τ b').order + (τ G).order)))
  rw [← PowerSeries.order_mul, ← PowerSeries.order_mul] at hs
  have ht := hs.trans (PowerSeries.min_order_le_order_add _ _)
  rw [← map_mul, ← map_mul, ← map_add, ← he, map_mul, PowerSeries.order_mul, hr0,
    zero_add, map_pow, PowerSeries.order_pow, hfo, nsmul_one] at ht
  exact_mod_cast ht

private lemma along_eval (a b c x y : A) (hu : x - c ≠ 0)
    (hy : y = a + b / (x - c)) {P : Four K} (hz : along a b c P = 0) :
    ev4 x y b c P = 0 := by
  have h := (trajectory_iff (AlgHom.id K A) x y a b c (Units.mk0 _ hu) rfl hy P).mpr hz
  have e := congrArg PowerSeries.constantCoeff h
  rw [constantCoeff_trajHom, map_zero] at e
  exact e

private def plane (u v : K) : Four K :=
  (X .Y - C v) * (X .X - X .c) * (C u - X .c) + X .b * (X .X - C u)

private lemma factor_at {P : Four K} (hP : P ≠ 0) {t : K × K × K}
    (ht : atGraph t P = 0) : ∃ L, L ∣ P ∧ Prime L ∧ atGraph t L = 0 := by
  induction P using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (hP rfl).elim
  | h₂ F hF => exact ((hF.map (atGraph t)).ne_zero ht).elim
  | h₃ F L hF hL ih =>
    rw [map_mul, mul_eq_zero] at ht
    rcases ht with h | h
    · exact ⟨L, dvd_mul_right _ _, hL, h⟩
    · obtain ⟨R, hR, hr, hz⟩ := ih hF h
      exact ⟨R, dvd_mul_of_dvd_right hR _, hr, hz⟩

private lemma plane_dvd [CharP K p] {H : Four K} (hh : Prime H) (hd : degXY H ≤ d)
    (hp : 2 * d < p) (hs : H ∣ trajDeriv H 1) {u v : K}
    (he : specXY u v H = 0) : H ∣ plane u v := by
  let t : K × K × K := (v, 0, u - 1)
  have ht : atGraph t (plane u v) = 0 := by simp [plane, atGraph, toRat3, pt, t]
  have hn : plane u v ≠ 0 := by
    intro h
    have := congrArg (ev4 (u + 1) v 1 u) h
    simp [plane, ev4] at this
  obtain ⟨L,hl,hL,hz⟩ := factor_at hn ht
  let I := Ideal.span ({L} : Set (Four K))
  have : I.IsPrime := (Ideal.span_singleton_prime hL.ne_zero).mpr hL
  let A := FractionRing (Four K ⧸ I)
  let g := (Algebra.algHom K _ A).comp (Ideal.Quotient.mkₐ K I)
  have hk (P : Four K) : g P = 0 ↔ L ∣ P := by
    change algebraMap _ A (Ideal.Quotient.mk I P) = 0 ↔ _
    rw [map_eq_zero_iff _ (IsFractionRing.injective _ A), Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton
  have open_chart (P : Four K) (hn : atGraph t P ≠ 0) : g P ≠ 0 := by
    intro h
    have := map_dvd (atGraph t) ((hk P).mp h)
    rw [hz, zero_dvd_iff] at this
    exact hn this
  let x := g (X .X)
  let y := g (X .Y)
  let b := g (X .b)
  let c := g (X .c)
  let U := algebraMap K A u
  let V := algebraMap K A v
  have hx : x - c ≠ 0 := by
    rw [show x - c = g (X .X - X .c) by rw [map_sub]]
    apply open_chart
    simpa [atGraph, toRat3, pt, t] using xne (u - 1)
  have hu : U - c ≠ 0 := by
    rw [show U - c = g (C u - X .c) by
      simp only [U, c, map_sub, MvPolynomial.C_eq_algebraMap, AlgHom.commutes]]
    apply open_chart
    simp [atGraph, toRat3, pt, t]
  have hv : ev4 U V b c H = 0 := by
    let e : MvPolynomial Var2 K →ₐ[K] A := aeval fun | .b => b | .c => c
    have eq : ev4 U V b c = e.comp (specXY u v) := by
      ext i; cases i <;> simp [ev4, e, specXY, U, V]
    rw [eq, AlgHom.comp_apply, he, map_zero]
  let a := V - b / (U - c)
  have ha : V = a + b / (U - c) := (sub_add_cancel _ _).symm
  have hτ := stable_trajectory U V b c (Units.mk0 _ hu) rfl hd hp hs hv
  have hal := (trajectory_iff (AlgHom.id K A) U V a b c (Units.mk0 _ hu) rfl ha H).mp hτ
  have hy : y = a + b / (x - c) := by
    have heq : (y - V) * (x - c) * (U - c) + b * (x - U) = 0 := by
      simpa only [plane, x, y, b, c, U, V, map_mul, map_sub, map_add,
        MvPolynomial.C_eq_algebraMap, AlgHom.commutes] using
        (hk _).mpr hl
    unfold a
    field_simp
    linear_combination heq
  have hg : ev4 x y b c = g := by ext i; cases i <;> simp [ev4, x, y, b, c]
  have hlh := along_eval a b c x y hx hy hal
  rw [hg, hk] at hlh
  exact (hL.irreducible.associated_of_dvd hh.irreducible hlh).symm.dvd.trans hl

private lemma spec_unique [CharP K p] {H : Four K} (hh : Prime H) (hd : degXY H ≤ d)
    (hp : 2 * d < p) (hs : H ∣ trajDeriv H 1) {u v u' v' : K}
    (he : specXY u v H = 0) (he' : specXY u' v' H = 0) : (u,v) = (u',v') := by
  have h := map_dvd (specXY u' v') (plane_dvd hh hd hp hs he)
  rw [he', zero_dvd_iff] at h
  have ht (b c : K) : (v' - v) * (u' - c) * (u - c) + b * (u' - u) = 0 := by
    have := congrArg (eval (fun | Var2.b => b | .c => c)) h
    simpa [specXY, plane] using this
  have hu : u' = u := by simpa [sub_eq_zero] using ht 1 u
  subst u'
  have hv : v' = v := by simpa [sub_eq_zero] using ht 0 (u - 1)
  rw [hv]

private lemma pull_eval (x y a b c : A) (he : (y - a) * (x - c) = b) (Q : Three K) :
    ev4 x y b c (clearedSurfacePullback Q Q.totalDegree) =
      (x - c) ^ Q.totalDegree * aeval ![a,b - a * c,c] Q := by
  subst b
  have h := clearedSurfacePullback_eval_eq x y a c Q le_rfl
  refine h.trans ?_
  congr 2
  apply congrArg (fun v : Fin 3 → A => aeval (R := K) v)
  funext i
  fin_cases i <;> simp
  ring

private lemma graph_pull (t : K × K × K) (Q : Three K)
    (hz : atGraph t (clearedSurfacePullback Q Q.totalDegree) = 0) :
    eval ![t.1, t.2.1 - t.1 * t.2.2, t.2.2] Q = 0 := by
  let i := RatFunc.C (K := K)
  let y := i t.1 + i t.2.1 / (RatFunc.X - i t.2.2)
  have hh : atGraph t = (ev4 RatFunc.X y (i t.2.1) (i t.2.2)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [atGraph, toRat3, ev4]
    · intro v; cases v <;> simp [atGraph, toRat3, pt, ev4, y, i]
  rw [hh] at hz
  change ev4 _ _ _ _ _ = 0 at hz
  have he : (y - i t.1) * (RatFunc.X - i t.2.2) = i t.2.1 := by
    rw [show y - i t.1 = _ from add_sub_cancel_left _ _, div_mul_cancel₀ _ (xne _)]
  rw [pull_eval _ _ _ _ _ he, mul_eq_zero, or_iff_right (pow_ne_zero _ (xne _))] at hz
  have e : (aeval (R := K) ![i t.1, i t.2.1 - i t.1 * i t.2.2, i t.2.2]).toRingHom =
      i.comp (eval ![t.1, t.2.1 - t.1 * t.2.2, t.2.2]) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [i]
    · intro j; fin_cases j <;> simp
  apply (map_eq_zero_iff _ i.injective).mp
  change (i.comp _) Q = 0
  rw [← e]
  exact hz

private lemma const_iff (q : Ideal (Three K)) [q.IsPrime] (P : Four K) :
    toRat3 P ∈ constCurvePrime q ↔
      along (genericPoint q (X 0)) (genericPoint q (X 1) +
        genericPoint q (X 0) * genericPoint q (X 2)) (genericPoint q (X 2)) P = 0 := by
  let g := genericPoint q
  let l := extendConstants K (Frac3 q)
  have he : (eval₂Hom l.toRingHom (constCurveCoords q)).comp toRat3 =
      along (g (X 0)) (g (X 1) + g (X 0) * g (X 2)) (g (X 2)) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, toRat3, eval₂Hom_C, along]
      exact l.commutes a
    · intro v
      cases v <;> simp [along, toRat3, constCurveCoords, l, extendConstants_X, g]
      field_simp [xne]
      ring
  exact iff_of_eq (congrArg (fun f : Four K →+* RatFunc (Frac3 q) => f P = 0) he)

private def OnComponent (J : Ideal (Chart K)) (t : K × K × K) : Prop :=
  ∀ P ∈ J, eval (pt t) P = 0

private lemma descend {F G : Four K} {J : Ideal (Chart K)} [J.IsPrime]
    (hj : J ∈ (Ideal.span {toRat3 F, toRat3 G}).minimalPrimes)
    (x y b c : A) (u : Aˣ) (hu : x - c = u) (hb : b ≠ 0)
    (hk : ∀ P : Four K, toRat3 P ∈ J ↔ ev4 x y b c P = 0)
    (hF : trajHom x y b c u F = 0) (hG : trajHom x y b c u G = 0) :
    ∃ q : Ideal (Three K), ∃ _ : q.IsPrime,
      X 1 + X 0 * X 2 ∉ q ∧ J = constCurvePrime q ∧
      ∀ t, OnComponent J t → ∀ Q ∈ q, eval ![t.1,t.2.1 - t.1 * t.2.2,t.2.2] Q = 0 := by
  let a := y - b / (x - c)
  let g := aeval (R := K) ![a, b - a * c, c]
  let q := RingHom.ker g
  have hq : q.IsPrime := RingHom.ker_isPrime _
  have he : (y - a) * (x - c) = b := by
    unfold a
    rw [sub_sub_cancel, div_mul_cancel₀ _ (hu ▸ u.ne_zero)]
  obtain ⟨i,hi⟩ := map_generic q g rfl
  have ht (P : Four K) : toRat3 P ∈ constCurvePrime q ↔ trajHom x y b c u P = 0 := by
    rw [const_iff]
    have h₀ : i (genericPoint q (X 0)) = a := by simp [hi, g]
    have h₁ : i (genericPoint q (X 1) + genericPoint q (X 0) * genericPoint q (X 2)) = b := by
      simp [hi, g]
    have h₂ : i (genericPoint q (X 2)) = c := by simp [hi, g]
    have h := trajectory_iff i x y (genericPoint q (X 0))
      (genericPoint q (X 1) + genericPoint q (X 0) * genericPoint q (X 2))
      (genericPoint q (X 2)) u (by rwa [h₂]) (by rw [h₀, h₁, h₂]; exact
        (sub_add_cancel _ _).symm) P
    rwa [h₁, h₂, iff_comm] at h
  have hle : constCurvePrime q ≤ J := by
    intro r hr
    obtain ⟨D,P,hD,hP⟩ := clear_den r
    have h := (ht P).mp (hP ▸ Ideal.mul_mem_left _ (toRat3 D) hr)
    have hh := congrArg PowerSeries.constantCoeff h
    rw [constantCoeff_trajHom, map_zero] at hh
    have hm := (hk P).mpr hh
    rw [← hP] at hm
    exact (Ideal.IsPrime.mem_or_mem ‹J.IsPrime› hm).resolve_left
      fun hd => Ideal.IsPrime.ne_top' (J.eq_top_of_isUnit_mem hd hD)
  refine ⟨q,hq, ?_, le_antisymm (hj.2 ⟨inferInstance, ?_⟩ hle) hle, ?_⟩
  · simpa [q, RingHom.mem_ker, g] using hb
  · rw [Ideal.span_le]
    rintro P (rfl | hP)
    · exact (ht F).mpr hF
    · obtain rfl : P = toRat3 G := hP
      exact (ht G).mpr hG
  · intro t h Q hQ
    apply graph_pull
    apply h
    rw [hk, pull_eval _ _ _ _ _ he, show aeval (R := K) ![a,b - a * c,c] Q = 0 from hQ,
      mul_zero]

private lemma finite_cut [CharP K p] {F G : Four K} {J : Ideal (Chart K)} [J.IsPrime]
    (hj : J ∈ (Ideal.span {toRat3 F, toRat3 G}).minimalPrimes)
    (x y b c : A) (u : Aˣ) (hu : x - c = u)
    (hk : ∀ P : Four K, toRat3 P ∈ J ↔ ev4 x y b c P = 0)
    (he : ∃ n < p, PowerSeries.coeff n (trajHom x y b c u F) ≠ 0 ∨
      PowerSeries.coeff n (trajHom x y b c u G) ≠ 0) :
    ∃ P ∈ ({F,G} : Set (Four K)), ∃ n ≤ localLen (Ideal.span {toRat3 F, toRat3 G}) J,
      toRat3 (trajDeriv P n) ∉ J := by
  classical
  let τ := trajHom (K := K) x y b c u
  let n := Nat.find he
  have hn := Nat.find_spec he
  change n < p ∧ (PowerSeries.coeff n (τ F) ≠ 0 ∨ PowerSeries.coeff n (τ G) ≠ 0) at hn
  have hlo (i) (hi : i < n) :
      PowerSeries.coeff i (τ F) = 0 ∧ PowerSeries.coeff i (τ G) = 0 := by
    have h := Nat.find_min he hi
    simpa [hi.trans hn.1, τ] using h
  have hlen : n ≤ localLen (Ideal.span {toRat3 F, toRat3 G}) J := by
    cases hn' : n with
    | zero => exact Nat.zero_le _
    | succ r =>
      rw [hn'] at hn hlo
      exact order_length hj x y b c u hu hk hn.1 (fun i hi => (hlo i hi).1)
        (fun i hi => (hlo i hi).2) hn.2
  rcases hn.2 with h | h
  · exact ⟨F, by simp, n, hlen, fun hz => h ((coeff_test _ _ _ _ _ hu F hn.1).mp
      ((hk _).mp hz))⟩
  · exact ⟨G, by simp, n, hlen, fun hz => h ((coeff_test _ _ _ _ _ hu G hn.1).mp
      ((hk _).mp hz))⟩

open Classical in
private def Rich (P : Finset (K × K)) (k : ℕ) (t : K × K × K) : Prop :=
  t.2.1 ≠ 0 ∧ k ≤ (P.filter fun r => r.1 ≠ t.2.2 ∧
    (r.2 - t.1) * (r.1 - t.2.2) = t.2.1).card

private lemma card_cut {J : Ideal (Chart K)} [J.IsPrime]
    (hd : Algebra.trdeg (RatFunc K) (Frac3 J) ≤ 1)
    (T : Finset (K × K × K)) (ht : ∀ t ∈ T, OnComponent J t)
    {F : Four K} (hf : ∀ t ∈ T, atGraph t F = 0)
    {n l : ℕ} (hc : toRat3 (trajDeriv F n) ∉ J)
    (hy : degY4 F ≤ d) (hb : degBC F ≤ 3 * m) (hm : 1 ≤ m) (hl : 1 ≤ l) (hn : n ≤ l) :
    T.card ≤ d * (l * degA J) + 5 * m * (l * degB J) := by
  let D := toRat3 (trajDeriv F n)
  obtain ⟨hfin, hcard⟩ := card_zeros_le_degA_degB J hd D hc
  have hsub : pt '' (T : Set (K × K × K)) ⊆ ratZeros J D := by
    rintro _ ⟨t, h, rfl⟩
    exact ⟨ht t h, deriv_graph (hf t h) n⟩
  have ha : degY3 D ≤ d * l :=
    (rat_degrees _).1.trans ((degY4_trajDeriv_le F n).trans
      (hy.trans (Nat.le_mul_of_pos_right d hl)))
  have hbc : degBC3 D ≤ 5 * m * l := by
    refine (rat_degrees _).2.trans ((degBC_trajDeriv_le F n).trans ?_)
    nlinarith [Nat.mul_le_mul_left m hl, Nat.mul_le_mul_right l hm]
  have hle := (Set.ncard_le_ncard hsub hfin).trans hcard
  rw [Set.ncard_image_of_injective _ pt_inj, Set.ncard_coe_finset] at hle
  rw [← mul_assoc, ← mul_assoc (5 * m)]
  exact hle.trans (Nat.add_le_add (Nat.mul_le_mul_right _ ha) (Nat.mul_le_mul_right _ hbc))

private lemma component_bound [IsAlgClosed K] [CharP K p]
    (P : Finset (K × K)) (par : Parameters P.card k p d m)
    {F G : Four K} (hf : Prime (toRat3 F)) (hg : ¬ toRat3 F ∣ toRat3 G)
    (hfd : degXY F ≤ d) (hfb : degBC F ≤ m)
    (hgd : degY4 G ≤ d) (hgb : degBC G ≤ 3 * m)
    (hcase : degXY G ≤ d ∨ G = trajDeriv F 1)
    {J : Ideal (Chart K)} [J.IsPrime]
    (hj : J ∈ (Ideal.span {toRat3 F, toRat3 G}).minimalPrimes)
    (T : Finset (K × K × K)) (ht : ∀ t ∈ T, Rich P k t)
    (hz : ∀ t ∈ T, atGraph t F = 0 ∧ atGraph t G = 0)
    (hon : ∀ t ∈ T, OnComponent J t) :
    let l := localLen (Ideal.span {toRat3 F, toRat3 G}) J
    T.card ≤ d * (l * degA J) + 5 * m * (l * degB J) := by
  classical
  intro l
  obtain he | ⟨t, ht'⟩ := T.eq_empty_or_nonempty
  · simp [he]
  have hd := component_dim hf hg J hj.1.2
  have hl : 1 ≤ l := one_le_localLen_of_mem_minimalPrimes hj
  let A := Frac3 J
  let g := genericPoint J
  let _ : Algebra K A := ((algebraMap (RatFunc K) A).comp RatFunc.C).toAlgebra
  let x := algebraMap (RatFunc K) A RatFunc.X
  let y := g (X 0)
  let b := g (X 1)
  let c := g (X 2)
  have hk (R : Four K) : toRat3 R ∈ J ↔ ev4 x y b c R = 0 := by
    have he : g.toRingHom.comp toRat3 = (ev4 x y b c).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro a
        change g (toRat3 (C a)) = ev4 x y b c (C a)
        rw [toRat3, eval₂Hom_C, RingHom.comp_apply, ev4, aeval_C]
        exact g.commutes (RatFunc.C a)
      · intro i
        change g (toRat3 (X i)) = ev4 x y b c (X i)
        rw [toRat3, eval₂Hom_X', ev4, aeval_X]
        cases i
        · exact g.commutes RatFunc.X
        · rfl
        · rfl
        · rfl
    refine Iff.trans (b := toRat3 R ∈ RingHom.ker (genericPoint J)) ?_ ?_
    · rw [generic_ker]
    rw [RingHom.mem_ker]
    exact iff_of_eq (congrArg (fun f : Four K →+* A => f R = 0) he)
  have hn (R : Four K) (hr : atGraph t R ≠ 0) : ev4 x y b c R ≠ 0 :=
    fun h => hr (hon t ht' _ ((hk R).mpr h))
  have hb : b ≠ 0 := by
    intro h
    apply hn (X .b) (by
      simpa [atGraph, toRat3, pt] using (map_ne_zero_iff RatFunc.C
        RatFunc.C_injective).mpr (ht t ht').1)
    rw [ev4, aeval_X]
    exact h
  have hu : x - c ≠ 0 := by
    intro h
    apply hn (X .X - X .c) (by simpa [atGraph, toRat3, pt] using xne t.2.2)
    rw [map_sub, ev4, aeval_X, aeval_X]
    exact h
  let u := Units.mk0 _ hu
  let τ := trajHom (K := K) x y b c u
  by_cases hall : τ F = 0 ∧ τ G = 0
  · obtain ⟨q,hq,hdet,hj',hvan⟩ := descend hj x y b c u rfl hb hk hall.1 hall.2
    have hdim : Algebra.trdeg K (Frac3 q) = 1 := by
      subst J
      exact const_dim q hj hd
    have hle := card_rich_on_constCurve_le q hdim hdet J hj' P T k par.large
      (fun r hr => ⟨(ht r hr).1, hvan r (hon r hr), (ht r hr).2⟩)
    apply le_trans _ (Nat.le_add_right _ _)
    apply le_of_mul_le_mul_left _ (show 0 < k - 2 from by have := par.large; omega)
    calc
      _ ≤ P.card * degA J := hle
      _ ≤ (k - 2) * d * (l * degA J) :=
        Nat.mul_le_mul par.density (Nat.le_mul_of_pos_left _ hl)
      _ = _ := by ring
  have he : ∃ n < p, PowerSeries.coeff n (τ F) ≠ 0 ∨ PowerSeries.coeff n (τ G) ≠ 0 := by
    by_cases h : τ F = 0
    · have hg' : τ G ≠ 0 := fun he => hall ⟨h,he⟩
      rcases hcase with hgd' | rfl
      · obtain ⟨n,hn,hne⟩ := exists_coeff_trajHom_ne_zero_le x y b c u rfl hgd' hg'
        exact ⟨n, hn.trans_lt par.char, Or.inr hne⟩
      · exfalso
        apply hg'
        rw [← trajHom_trajDeriv x y b c u rfl F 1]
        change trajHom x y b c u F = 0 at h
        simp [h]
    · obtain ⟨n,hn,hne⟩ := exists_coeff_trajHom_ne_zero_le x y b c u rfl hfd h
      exact ⟨n, hn.trans_lt par.char, Or.inl hne⟩
  obtain ⟨R,hR,n,hn,hc⟩ := finite_cut hj x y b c u rfl hk he
  rcases (show R = F ∨ R = G from hR) with rfl | rfl
  · exact card_cut hd T hon (fun r hr => (hz r hr).1) hc
      ((degY4_le_degXY _).trans hfd) (by omega) par.pos hl hn
  · exact card_cut hd T hon (fun r hr => (hz r hr).2) hc hgd hgb par.pos hl hn

private lemma intersection_bound [IsAlgClosed K] [CharP K p]
    (P : Finset (K × K)) (par : Parameters P.card k p d m)
    {F G : Four K} (hf : Prime (toRat3 F)) (hg : ¬ toRat3 F ∣ toRat3 G)
    (hfd : degXY F ≤ d) (hfb : degBC F ≤ m)
    (hgd : degY4 G ≤ d) (hgb : degBC G ≤ 3 * m)
    (hcase : degXY G ≤ d ∨ G = trajDeriv F 1)
    (T : Finset (K × K × K)) (ht : ∀ t ∈ T, Rich P k t)
    (hz : ∀ t ∈ T, atGraph t F = 0 ∧ atGraph t G = 0) :
    T.card ≤ 8 * d * m * degBC F + 15 * m ^ 2 * degXY F := by
  classical
  let I := Ideal.span {toRat3 F, toRat3 G}
  let _ := (I.finite_minimalPrimes_of_isNoetherianRing _).fintype
  let U (J : I.minimalPrimes) := T.filter (OnComponent J.val)
  have hc : T ⊆ Finset.univ.biUnion U := by
    intro t h
    let L := RingHom.ker (eval (pt t))
    have : L.IsPrime := RingHom.ker_isPrime _
    have hle : I ≤ L := by
      unfold I
      rw [Ideal.span_le]
      rintro r (rfl | hr)
      · exact (hz t h).1
      · obtain rfl : r = toRat3 G := hr
        exact (hz t h).2
    obtain ⟨J,hj,hjl⟩ := Ideal.exists_minimalPrimes_le hle
    exact Finset.mem_biUnion.mpr ⟨⟨J,hj⟩, Finset.mem_univ _, Finset.mem_filter.mpr
      ⟨h, fun _ hr => hjl hr⟩⟩
  let a (J : I.minimalPrimes) :=
    let _ := J.property.1.1
    localLen I J.val * degA J.val
  let b (J : I.minimalPrimes) :=
    let _ := J.property.1.1
    localLen I J.val * degB J.val
  have hG : toRat3 G ≠ 0 := fun h => hg (h.symm ▸ dvd_zero _)
  have hr := hf.irreducible.isRelPrime_iff_not_dvd.mpr hg
  have ha : ∑ J, a J ≤ degBC F * (3 * m) :=
    (sum_localLen_mul_degA_le hf.ne_zero hG hr).trans
      (Nat.mul_le_mul (rat_degrees F).2 ((rat_degrees G).2.trans hgb))
  have hb : ∑ J, b J ≤ degXY F * (3 * m) + degBC F * d :=
    (sum_localLen_mul_degB_le hf.ne_zero hG hr).trans (Nat.add_le_add
      (Nat.mul_le_mul ((rat_degrees F).1.trans (degY4_le_degXY _))
        ((rat_degrees G).2.trans hgb))
      (Nat.mul_le_mul (rat_degrees F).2 ((rat_degrees G).1.trans hgd)))
  calc
    _ ≤ ∑ J, (U J).card := (Finset.card_le_card hc).trans Finset.card_biUnion_le
    _ ≤ ∑ J, (d * a J + 5 * m * b J) := by
      refine Finset.sum_le_sum fun J _ => ?_
      have := J.property.1.1
      exact component_bound P par hf hg hfd hfb hgd hgb hcase J.property (U J)
        (fun t h => ht t (Finset.mem_filter.mp h).1)
        (fun t h => hz t (Finset.mem_filter.mp h).1)
        (fun _ h => (Finset.mem_filter.mp h).2)
    _ = d * (∑ J, a J) + 5 * m * (∑ J, b J) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ d * (degBC F * (3 * m)) + 5 * m * (degXY F * (3 * m) + degBC F * d) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ ha) (Nat.mul_le_mul_left _ hb)
    _ = _ := by ring

private lemma surface_interp [CharP K p]
    (P : Finset (K × K)) (par : Parameters P.card k p d m)
    {F : Four K} (hf : Prime F) (hd : degXY F ≤ d) (hb : degBC F ≤ m)
    (hs : F ∣ trajDeriv F 1)
    (T : Finset (K × K × K)) (ht : ∀ t ∈ T, Rich P k t)
    (hz : ∀ t ∈ T, atGraph t F = 0) (hne : T.Nonempty) :
    ∃ G ∈ bidegreeSpace K d m, ¬ F ∣ G ∧ ∀ t ∈ T, atGraph t G = 0 := by
  classical
  let bad (r : K × K) := specXY r.1 r.2 F = 0
  let P' := P.filter (fun r => ¬ bad r)
  let matchAt (t : K × K × K) (r : K × K) :=
    r.1 ≠ t.2.2 ∧ (r.2 - t.1) * (r.1 - t.2.2) = t.2.1
  have hgood (t) (h : t ∈ T) : k - 1 ≤ (P'.filter (matchAt t)).card := by
    let S := P.filter (matchAt t)
    have hlo : k ≤ S.card := (ht t h).2
    have hbad : (S.filter bad).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro x hx y hy
      exact spec_unique hf hd par.char hs (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
    have he : P'.filter (matchAt t) = S.filter (fun r => ¬ bad r) := by
      ext; simp [P', S, and_right_comm]
    rw [he]
    have := Finset.card_filter_add_card_filter_not (s := S) bad
    omega
  have hgraph (t) (h : t ∈ T) : graphPoly F (degXY F) t.1 t.2.1 t.2.2 = 0 :=
    (graph_iff le_rfl t).mpr (hz t h)
  have hpos : 1 ≤ degBC F := by
    obtain ⟨t, ht'⟩ := hne
    obtain ⟨r,hr⟩ := Finset.card_pos.mp
      (lt_of_lt_of_le (by have := par.large; omega : 0 < k - 1) (hgood t ht'))
    obtain ⟨hr',hu,hv⟩ := Finset.mem_filter.mp hr
    have hne' := (Finset.mem_filter.mp hr').2
    have he := eval_specXY_eq_zero_of_graphPoly_eq_zero le_rfl (hgraph t ht') hu hv
    have hdeg := totalDegree_specXY_le r.1 r.2 F
    by_contra! h
    have hC := totalDegree_eq_zero_iff_eq_C.mp
      (show (specXY r.1 r.2 F).totalDegree = 0 by omega)
    apply hne'
    unfold bad
    rw [hC, eval_C] at he
    exact hC.trans (by rw [he, map_zero])
  obtain ⟨G,hG,hnd,hvan⟩ := exists_interp_poly_surface P' F hf.ne_zero hpos hb rfl
    (fun _ h => (Finset.mem_filter.mp h).2)
    (par.second (Finset.card_filter_le _ _) hpos hb) par.order
  exact ⟨G,hG,hnd, fun t h => (graph_iff (mem_bidegreeSpace_iff.mp hG).1 t).mp
    (hvan _ _ _ (hgraph t h) (hgood t h))⟩

private lemma factor_bound [IsAlgClosed K] [CharP K p]
    (P : Finset (K × K)) (par : Parameters P.card k p d m)
    {F : Four K} (hf : Prime F) (hd : degXY F ≤ d) (hb : degBC F ≤ m)
    (T : Finset (K × K × K)) (ht : ∀ t ∈ T, Rich P k t)
    (hz : ∀ t ∈ T, atGraph t F = 0) :
    T.card ≤ 8 * d * m * degBC F + 15 * m ^ 2 * degXY F := by
  obtain rfl | hne := T.eq_empty_or_nonempty
  · simp
  have hu : ¬ IsUnit (toRat3 F) := by
    obtain ⟨t,h⟩ := hne
    exact fun hunit => (hunit.map (eval (pt t))).ne_zero (hz t h)
  have hr := rat_prime hf hu
  by_cases hs : F ∣ trajDeriv F 1
  · obtain ⟨G,hG,hnd,hv⟩ := surface_interp P par hf hd hb hs T ht hz hne
    obtain ⟨hgd,hgb⟩ := mem_bidegreeSpace_iff.mp hG
    exact intersection_bound P par hr (mt (rat_dvd hf hu G).mp hnd) hd hb
      ((degY4_le_degXY _).trans hgd) (by omega) (Or.inl hgd) T ht
      (fun t h => ⟨hz t h, hv t h⟩)
  · exact intersection_bound P par hr (mt (rat_dvd hf hu _).mp hs) hd hb
      ((degY4_trajDeriv_le F 1).trans ((degY4_le_degXY F).trans hd))
      ((degBC_trajDeriv_le F 1).trans (by have := par.pos; omega))
      (Or.inr rfl) T ht (fun t h => ⟨hz t h, deriv_graph (hz t h) 1⟩)

private lemma product_bound [IsAlgClosed K] [CharP K p]
    (P : Finset (K × K)) (par : Parameters P.card k p d m)
    {F : Four K} (hf : F ≠ 0) (hd : degXY F ≤ d) (hb : degBC F ≤ m)
    (T : Finset (K × K × K)) (ht : ∀ t ∈ T, Rich P k t)
    (hz : ∀ t ∈ T, atGraph t F = 0) :
    T.card ≤ 8 * d * m * degBC F + 15 * m ^ 2 * degXY F := by
  classical
  induction F using UniqueFactorizationMonoid.induction_on_prime generalizing T with
  | h₁ => exact (hf rfl).elim
  | h₂ F hF =>
    have he : T = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
      fun t h => (hF.map (atGraph t)).ne_zero (hz t h)
    simp [he]
  | h₃ F H hF hH ih =>
    rw [degXY_mul_of_ne_zero hH.ne_zero hF] at hd ⊢
    rw [degBC_mul_of_ne_zero hH.ne_zero hF] at hb ⊢
    let hit (t : K × K × K) := atGraph t H = 0
    have hh := factor_bound P par hH (by omega) (by omega) (T.filter hit)
      (fun t h => ht t (Finset.mem_filter.mp h).1) (fun _ h => (Finset.mem_filter.mp h).2)
    have hrest := ih hF (by omega) (by omega) (T.filter fun t => ¬ hit t)
      (fun t h => ht t (Finset.mem_filter.mp h).1) (by
        intro t h
        obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp h
        have he := hz t h₁
        rw [map_mul, mul_eq_zero] at he
        exact he.resolve_left h₂)
    rw [← Finset.card_filter_add_card_filter_not (s := T) hit]
    exact (Nat.add_le_add hh hrest).trans (by ring_nf; exact le_rfl)

private lemma rich_triples [IsAlgClosed K] [CharP K p]
    (P : Finset (K × K)) (par : Parameters P.card k p d m)
    (T : Finset (K × K × K)) (ht : ∀ t ∈ T, Rich P k t) :
    T.card ≤ 100 * d * m ^ 2 := by
  obtain ⟨F,hF,hne,hvan⟩ := exists_interp_poly P par.first
    (par.order.trans_le (Nat.mul_le_mul_right _ (Nat.sub_le k 1)))
  obtain ⟨hd,hb⟩ := mem_bidegreeSpace_iff.mp hF
  have h := product_bound P par hne hd hb T ht (fun t ht' =>
    (graph_iff hd t).mp (hvan _ _ _ (ht t ht').2))
  calc
    _ ≤ 8 * d * m * m + 15 * m ^ 2 * d :=
      h.trans (Nat.add_le_add (Nat.mul_le_mul_left _ hb) (Nat.mul_le_mul_left _ hd))
    _ = 23 * (d * m ^ 2) := by ring
    _ ≤ 100 * (d * m ^ 2) := Nat.mul_le_mul_right _ (by decide)
    _ = _ := by ring

private lemma large_k (p : ℕ) [Fact p.Prime]
    (S : Set (ℙ (ZMod p) (Fin 2 → ZMod p)))
    (hs : (S.ncard : ℝ) ≤ 2 * Real.sqrt (p : ℝ))
    (k : ℕ) (hk : 4004 ≤ k) (hks : k ≤ S.ncard) :
    {g : PGL(Fin 2, ZMod p) | k ≤ (S ∩ g • S).ncard}.ncard * k ^ 5 ≤
      4004 ^ 5 * S.ncard ^ 6 := by
  classical
  let K := AlgebraicClosure (ZMod p)
  let R := {g : PGL(Fin 2, ZMod p) | k ≤ (S ∩ g • S).ncard}
  have : Finite (PGL(Fin 2, ZMod p)) :=
    Finite.of_surjective _ Matrix.ProjGenLinGroup.mk_surjective
  let _ := (Set.toFinite R).fintype
  obtain ⟨A,B,hA,hB,f,hf,h⟩ := chart_reduction p S k
  let P := A ×ˢ B
  have hM : P.card = S.ncard ^ 2 := by simp [P, hA, hB, sq]
  have hMp : P.card ≤ 4 * p := by
    rw [hM]
    have h' := pow_le_pow_left₀ (by positivity) hs 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at h'
    norm_num at h'
    exact_mod_cast h'
  obtain ⟨d,m,par,hm⟩ := parameters_exist hk (show k ^ 2 ≤ P.card by rw [hM]; gcongr) hMp
  let T : Finset (K × K × K) := Finset.univ.image f
  have ht : ∀ t ∈ T, Rich P k t := by
    intro t ht
    obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp ht
    exact h g
  have hcard : T.card = R.ncard := by
    rw [show T = Finset.univ.image f from rfl, Finset.card_image_of_injective _ hf,
      Finset.card_univ, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  change R.ncard * k ^ 5 ≤ _
  rw [← hcard]
  rw [hM, ← pow_mul] at hm
  exact (Nat.mul_le_mul_right _ (rich_triples P par T ht)).trans hm

end -- noncomputable

/-- Theorem 1.3 (`thm:rich`). -/
theorem rich_projectivities :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
      ∀ (S : Set (ℙ (ZMod p) (Fin 2 → ZMod p))),
        (S.ncard : ℝ) ≤ 2 * Real.sqrt (p : ℝ) →
      ∀ (k : ℕ), 3 ≤ k → k ≤ S.ncard →
        ({g : PGL(Fin 2, ZMod p) | k ≤ (S ∩ g • S).ncard}.ncard : ℝ) ≤
          C * (S.ncard : ℝ) ^ 6 / (k : ℝ) ^ 5 := by
  refine ⟨4004 ^ 5, by positivity, ?_⟩
  intro p inst _ S hs k hk hks
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  rw [le_div_iff₀ (pow_pos hk0 5)]
  by_cases hl : 4004 ≤ k
  · exact_mod_cast large_k p S hs k hl hks
  · rw [mul_comm ((4004 : ℝ) ^ 5)]
    exact mul_le_mul (small_k_rich_bound p S hk)
      (pow_le_pow_left₀ hk0.le (by exact_mod_cast (by omega : k ≤ 4004)) 5)
      (by positivity) (by positivity)

end Paley.Incidence

end
