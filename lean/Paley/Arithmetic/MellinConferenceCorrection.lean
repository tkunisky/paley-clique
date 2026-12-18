/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceAffine
import all Paley.Arithmetic.MellinPhaseAndMixed
import all Paley.Arithmetic.NecklaceLocalFourier
import all Paley.Arithmetic.NecklaceTwistedOrigin
import all Paley.Arithmetic.NecklaceKatzSealing
import Mathlib.Tactic

/-!
The constant term in quadratic convolution

In the other chart the constant error becomes a multiple of the quadratic character.
Arithmetic orthogonality separates the pure traces from these errors.
This avoids choosing a rational point where the transform is lisse.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinByConference.Curve

open AlgebraicGeometry CategoryTheory WeilSheaf FiniteField
open QuadraticKummer NecklaceMC NecklaceSealing FourierGeom MellinMultConv
open NecklaceTwistedOrigin MellinModTwoEuler

noncomputable section
section Early

variable {K : Type} [Field K] [Finite K] [Fact (ringChar K ≠ 2)]
attribute [local instance] extensionFintype extensionDecidableEq

local notation "E" => PadicAlgCl 2
local notation "L" n:max => galoisExtension K n
local notation "W" => LisseOnDenseOpen K 2
local notation "pt" => Spec (CommRingCat.of K)
local notation "Y" => affineLine K
local notation "i∞" => ProjectiveLine.infinityChart pt

local notation "q" => Fintype.card K
variable {ι : E →+* ℂ}
open Filter Topology

local notation "Q" => (Nat.card K : ℝ)

variable {P D : LisseOnDenseOpen K 2}

omit [Fact (ringChar K ≠ 2)] in
theorem mean_small {f : ∀ n, L n → ℝ} {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0))
    (h : ∀ n : ℕ, n ≠ 0 → ∀ x : L n, x ≠ 0 → ‖f n x‖ ≤ u n)
    {C : ℝ} (hc : ∀ n, ‖f n 0‖ ≤ C) :
    Tendsto (fun n ↦ (∑ x, f n x) / Q ^ n) atTop (𝓝 0) := by
  have hq : 1 < Q := by exact_mod_cast Finite.one_lt_card
  have he := (tendsto_const_nhds (x := C)).div_atTop
    (tendsto_pow_atTop_atTop_of_one_lt hq)
  refine squeeze_zero_norm' ?_ (show Tendsto (fun n ↦ C / Q ^ n + u n) atTop (𝓝 0) by
    simpa only [zero_add] using he.add hu)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hv := (norm_nonneg _).trans (h n hn.ne' 1 one_ne_zero)
  have hb : (Fintype.card (L n) : ℝ) = Q ^ n := by
    rw [← Nat.card_eq_fintype_card, nat_card_galoisExtension K n hn.ne', Nat.cast_pow]
  rw [norm_div, Real.norm_of_nonneg (by positivity : 0 ≤ Q ^ n),
    div_le_iff₀ (by positivity), add_mul, div_mul_cancel₀ _ (by positivity),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : L n))]
  refine (norm_add_le _ _).trans (add_le_add (hc n) ((norm_sum_le _ _).trans ?_))
  refine (Finset.sum_le_sum (fun x hx ↦ h n hn.ne' x (Finset.mem_erase.mp hx).1)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm (u n), ← hb]
  gcongr
  exact (Finset.card_le_univ _)

theorem SimplePure.same_of_small (hd : SimplePure ι D) (hp : SimplePure ι P)
    {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0))
    (h : ∀ n : ℕ, n ≠ 0 → ∀ x : L n, x ≠ 0 →
      ‖ι (values D n x - values P n x)‖ ≤ u n) :
    values D = values P := by
  by_contra hne
  obtain ⟨c, hc, hm⟩ := gram_self hd.simple hd.pure
  have hz := gram_distinct hd.simple hp.simple hd.pure hp.pure hne
  have h' : Mean (gram ι D D) 0 := by
    apply hz.of_diff
    simp_rw [gram, ← sub_div, ← Finset.sum_sub_distrib]
    obtain ⟨A, ha⟩ := uniform_values hd.pure
    obtain ⟨B, hb⟩ := uniform_pairing hd.pure hd.pure
    obtain ⟨C, hc⟩ := uniform_pairing hd.pure hp.pure
    refine mean_small (K := K) (u := fun n ↦ A * u n)
      (by simpa only [mul_zero] using hu.const_mul A) ?_ (C := B + C) fun n ↦
        (norm_sub_le _ _).trans (add_le_add (hb n _) (hc n _))
    intro n hn x hx
    rw [pairing, pairing, ← Complex.sub_re, ← mul_sub, ← map_sub, ← map_sub, Real.norm_eq_abs]
    apply (Complex.abs_re_le_norm _).trans
    rw [norm_mul, RCLike.norm_conj]
    exact mul_le_mul (ha n x) (h n hn x hx) (norm_nonneg _) ((norm_nonneg _).trans (ha n x))
  exact (Nat.cast_ne_zero.mpr hc.ne' : (c : ℝ) ≠ 0) (tendsto_nhds_unique hm h')

omit [Fact (ringChar K ≠ 2)] in
theorem tends_zero_half (ι : E →+* ℂ) (K : Type) [Field K] [Fintype K] :
    Tendsto (fun n : ℕ ↦ ‖ι ((halfTwist K 2 ι : E) ^ n)‖) atTop (𝓝 0) := by
  have hq : 1 < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.one_lt_card
  simp only [map_pow, map_halfTwist, norm_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
    (inv_lt_one_of_one_lt₀ ((Real.lt_sqrt zero_le_one).mpr (by rwa [one_pow])))

omit [Finite K] [Fact (ringChar K ≠ 2)] in
theorem tends_zero_tr [Fintype K] {M : FrobeniusModule.{1} E}
    (hw : M.HasWeightsAtMost ι q (-1)) :
    Tendsto (fun n : ℕ ↦ ‖ι (tr M n)‖) atTop (𝓝 0) := by
  have hq : 1 < (q : ℝ) := by exact_mod_cast Fintype.one_lt_card
  have hu := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by positivity : 0 ≤ (q : ℝ) ^ ((-1 : ℝ) / 2))
    (Real.rpow_lt_one_of_one_lt_of_neg hq (by norm_num))
  refine squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ hw.norm_map_trace_frobeniusEnd_pow_le n) ?_
  simpa only [mul_zero] using hu.const_mul (Module.finrank E M.carrier : ℝ)

/-- Inversion times the quadratic character, with its canonical boundary value. -/
def swap (P : W) : W := invert P.kummerTwist

theorem SimplePure.swap (hp : SimplePure ι P) : SimplePure ι (swap P) := hp.twist.inv

theorem swap_zero (P : W) (n : ℕ) :
    values (swap P) n 0 = tr (atInfinity P.kummerTwist) n := invert_zero _ _

theorem swap_value (P : W) {n : ℕ} (hn : n ≠ 0) {x : L n} (hx : x ≠ 0) :
    values (swap P) n x = chi E x⁻¹ * values P n x⁻¹ := by
  rw [swap, values_inv _ _ hx, values_twist _ hn (inv_ne_zero hx)]

section Algebra

omit [Finite K] [Fact (ringChar K ≠ 2)]
variable [Fintype K] [DecidableEq K]

theorem chi_inv {R : Type*} [Field R] {x : K} (hx : x ≠ 0) : chi R x⁻¹ = chi R x := by
  have he : chi R x⁻¹ * chi R x = 1 := by rw [← chi_mul, inv_mul_cancel₀ hx]; simp [chi]
  calc
    _ = chi R x⁻¹ * (chi R x) ^ 2 := by rw [chi_sq hx, mul_one]
    _ = _ := by rw [sq, ← mul_assoc, he, one_mul]

theorem H_swap (hq : q % 4 = 1) (b : E) (f g : K → E)
    (hg : ∀ x : K, x ≠ 0 → g x = chi E x⁻¹ * f x⁻¹) {t : K} (ht : t ≠ 0) :
    H b g t = chi E t * (H b f t⁻¹ - b * g 0) + b * f 0 := by
  have hu : ∑ x : Kˣ, chi E (t - x.val) * g x.val =
      chi E t * ∑ y : Kˣ, chi E (t⁻¹ - y.val) * f y.val := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.inv Kˣ) _ _ fun x ↦ ?_
    change _ = chi E t * (chi E (t⁻¹ - (x⁻¹).val) * f (x⁻¹).val)
    rw [Units.val_inv_eq_inv_val]
    rw [hg x.val x.ne_zero, ← mul_assoc, ← mul_assoc, ← chi_mul, ← chi_mul,
      show (t - x.val) * x.val⁻¹ = -(t * (t⁻¹ - x.val⁻¹)) by
        rw [sub_mul, mul_sub, mul_inv_cancel₀ ht, mul_inv_cancel₀ x.ne_zero, neg_sub],
      chi_neg hq]
  rw [H, H, sum_split, sum_split (fun x ↦ chi E (t⁻¹ - x) * f x), sub_zero, sub_zero,
    hu, chi_inv ht]
  linear_combination b * f 0 * chi_sq (R := E) ht

theorem H_swap_zero (hq : q % 4 = 1) (b : E) (f g : K → E)
    (hg : ∀ x : K, x ≠ 0 → g x = chi E x⁻¹ * f x⁻¹) :
    H b g 0 = -b * ∑ x, f x + b * f 0 := by
  have hu : ∑ x : Kˣ, chi E (0 - x.val) * g x.val = ∑ y : Kˣ, f y.val := by
    refine Fintype.sum_equiv (Equiv.inv Kˣ) _ _ fun x ↦ ?_
    change _ = f (x⁻¹).val
    rw [Units.val_inv_eq_inv_val, hg x.val x.ne_zero, zero_sub, chi_neg hq, ← mul_assoc,
      ← chi_mul, mul_inv_cancel₀ x.ne_zero, chi, map_one, Int.cast_one, one_mul]
  rw [H, sum_split, sum_split f, sub_self, chi_zero, zero_mul, zero_add, hu]
  ring

end Algebra

def basePoint (P : W) : P.U.finitePoints :=
  let h := (P.U ↘ pt).exists_mem_finitePoints
  ⟨h.choose, h.choose_spec⟩

def rk (P : W) : ℕ := Module.finrank E (P.sheaf.stalk (basePoint P)).carrier

theorem rk_eq (P : W) (x : P.U.finitePoints) :
    rk P = Module.finrank E (P.sheaf.stalk x).carrier :=
  let h := NecklaceLocalFourier.rank_on_open P (P.j.mapFinitePoints x) ⟨x.val, rfl⟩
  (h (basePoint P)).symm.trans (h x)

theorem rk_le (P : W) (x : (Y).finitePoints) :
    Module.finrank E (P.directImage.stalk x).carrier ≤ rk P :=
  finrank_stalk_directImage_le P _ x

theorem rk_along (P : W) {V : Scheme} [V.Over pt] (j : V ⟶ P.U) [IsOpenImmersion j]
    [QuasiCompact j] [IsDominant j] [j.IsOver pt] : rk (KatzMC.restrictAlong P j) = rk P := by
  let x : V.finitePoints := basePoint (KatzMC.restrictAlong P j)
  have he := finrank_stalk_upperStar j P.sheaf x
  exact he.trans (rk_eq P (j.mapFinitePoints x)).symm

theorem rk_restrict (P : W) : rk P.restrictToGm = rk P :=
  have := KatzMC.isDominant_puncturedOpen P
  rk_along P (KatzMC.puncturedOpen P).ι

theorem rk_rechart (P : W) (j : P.U ⟶ Y) [j.IsOver pt] [IsOpenImmersion j]
    [QuasiCompact j] : rk (rechart P j) = rk P := rk_eq (rechart P j) (basePoint P)

theorem rk_invert (P : W) : rk (invert P) = rk P :=
  (rk_rechart P.restrictToGm (invChart P)).trans (rk_restrict P)

theorem rk_twist (P : W) : rk P.kummerTwist = rk P := by
  let x := basePoint P.restrictToGm
  exact (rk_eq P.kummerTwist x).trans
    ((KatzMC.finrank_stalk_kummerTwist (KatzMC.puncturedCoordinate P) P.restrictToGm.sheaf x).trans
      (rk_restrict P))

attribute [local instance] shift_iso scale_iso

theorem rk_shift (P : W) (a : K) : rk (shift a P) = rk P := rk_rechart _ _

theorem rk_scale (P : W) (u : Kˣ) : rk (scale u P) = rk P := rk_rechart _ _

theorem rk_reflect (P : W) : rk (reflect P) = rk P := by rw [reflect, rk_scale, rk_shift]

theorem rk_twistAt (P : W) (a : K) : rk (twistAt a P) = rk P := by
  rw [twistAt, rk_shift, rk_twist, rk_shift]

theorem rk_swap (P : W) : rk (swap P) = rk P := by rw [swap, rk_invert, rk_twist]

theorem geometric_swap (hp : P.sheaf.IsGeometricallyIrreducible) :
    (swap P).sheaf.IsGeometricallyIrreducible :=
  geometric_invert (isGeometricallyIrreducible_kummerTwist_sheaf hp)

theorem simplePure_of_geo (hp : P.sheaf.IsGeometricallyIrreducible)
    (hw : P.sheaf.IsPunctuallyPureOfWeight ι 0) : SimplePure ι P :=
  ⟨isIrreducibleLisse_of_geometricallyIrreducible hp, hw⟩

end Early

section Compare

variable {K : Type} [Field K] [Fintype K] [Fact (ringChar K ≠ 2)]
attribute [local instance] extensionFintype extensionDecidableEq

local notation "E" => PadicAlgCl 2
local notation "L" n:max => galoisExtension K n
local notation "W" => LisseOnDenseOpen K 2
local notation "pt" => Spec (CommRingCat.of K)
local notation "Y" => affineLine K
local notation "i∞" => ProjectiveLine.infinityChart pt

local notation "q" => Fintype.card K
variable {ι : E →+* ℂ}
open Filter Topology

variable {P D : LisseOnDenseOpen K 2}

local notation "b" => (halfTwist K 2 ι : E)

theorem zero_decay (hp : P.sheaf.IsPunctuallyPureOfWeight ι 0) :
    Tendsto (fun n : ℕ ↦ ‖ι (b ^ n * values P n 0)‖) atTop (𝓝 0) := by
  obtain ⟨C, hc⟩ := uniform_values hp
  simp only [map_mul, norm_mul]
  refine squeeze_zero (fun n ↦ by positivity)
    (fun n ↦ mul_le_mul_of_nonneg_left (hc n 0) (norm_nonneg _)) ?_
  simpa only [zero_mul] using (tends_zero_half ι K).mul_const C

theorem split_sign {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) {a c : E}
    (h : ∀ t : K, t ≠ 0 → chi E t * a + c = 0) : a = 0 ∧ c = 0 := by
  obtain ⟨x, hx⟩ := quadraticChar_exists_neg_one (Paley.Basic.ringChar_ne_two_of_card_mod_four hq)
  have hx' : x ≠ 0 := by rintro rfl; simp at hx
  have h₁ := h 1 one_ne_zero
  have h₂ := h x hx'
  simp only [chi, map_one, Int.cast_one, hx, Int.cast_neg, neg_one_mul, one_mul] at h₁ h₂
  constructor
  · linear_combination (h₁ - h₂) / 2
  · linear_combination (h₁ + h₂) / 2

variable {G T : LisseOnDenseOpen K 2}

private lemma compare_swap (hq : q % 4 = 1) {c d : ℕ → E}
    (h : ∀ n : ℕ, n ≠ 0 → H (b ^ n) (values D n) = values G n + fun _ ↦ c n)
    (h' : ∀ n : ℕ, n ≠ 0 → H (b ^ n) (values (swap D) n) = values T n + fun _ ↦ d n)
    (n : ℕ) (hn : n ≠ 0) (x : L n) (hx : x ≠ 0) :
    values T n x - values (swap G) n x =
      chi E x * (c n - b ^ n * values (swap D) n 0) + (b ^ n * values D n 0 - d n) := by
  have he := H_swap (extension_card hq hn) (b ^ n) (values D n) (values (swap D) n)
    (fun _ hx ↦ swap_value D hn hx) hx
  rw [h _ hn, h' _ hn, Pi.add_apply, Pi.add_apply] at he
  rw [swap_value _ hn hx, chi_inv hx]
  linear_combination he

theorem Conference.swap_equality (hq : q % 4 = 1) (hd : SimplePure ι D)
    (hg : SimplePure ι G) (ht : SimplePure ι T) (h : Conference ι D G)
    (h' : Conference ι (swap D) T) :
    values T = values (swap G) ∧ ∀ n : ℕ, n ≠ 0 →
      H (b ^ n) (values D n) =
        values G n + fun _ ↦ b ^ n * tr (atInfinity D.kummerTwist) n := by
  obtain ⟨M, hw, hm⟩ := h
  obtain ⟨N, hw', hn⟩ := h'
  have he := compare_swap (D := D) (T := T) (G := G) (ι := ι) (c := tr M) (d := tr N)
    hq hm hn
  have hv : values T = values (swap G) := by
    let u (n : ℕ) := (‖ι (tr M n)‖ + ‖ι (b ^ n * values (swap D) n 0)‖) +
      (‖ι (b ^ n * values D n 0)‖ + ‖ι (tr N n)‖)
    have hu : Tendsto u atTop (𝓝 0) := by
      simpa only [zero_add] using ((tends_zero_tr hw).add (zero_decay hd.swap.pure)).add
        ((zero_decay hd.pure).add (tends_zero_tr hw'))
    apply ht.same_of_small hg.swap hu
    intro n hn x hx
    rw [he n hn x hx, map_add, map_mul, map_sub, map_sub]
    refine (norm_add_le _ _).trans (add_le_add ?_ (norm_sub_le _ _))
    rw [norm_mul, chi, map_intCast]
    exact (mul_le_of_le_one_left (norm_nonneg _) (chi_norm_le x)).trans (norm_sub_le _ _)
  refine ⟨hv, fun n hn' ↦ ?_⟩
  have hs := split_sign (extension_card hq hn') (a := tr M n - b ^ n * values (swap D) n 0)
    (c := b ^ n * values D n 0 - tr N n) (fun t h ↦ by rw [← he n hn' t h, hv, sub_self])
  rw [← swap_zero, ← sub_eq_zero.mp hs.1]
  exact hm n hn'

theorem Conference.sum (hq : q % 4 = 1) (hd : SimplePure ι D)
    (hg : SimplePure ι G) (ht : SimplePure ι T) (h : Conference ι D G)
    (h' : Conference ι (swap D) T) (n : ℕ) (hn : n ≠ 0) :
    tr (atInfinity G.kummerTwist) n = -(b ^ n) * ∑ x, values D n x := by
  obtain ⟨hv, he⟩ := h.swap_equality hq hd hg ht h'
  obtain ⟨N, _, hN⟩ := h'
  have hs := compare_swap (D := D) (T := T) (G := G) (ι := ι)
    (c := fun i ↦ b ^ i * tr (atInfinity D.kummerTwist) i) (d := tr N)
    hq he hN n hn 1 one_ne_zero
  rw [hv, sub_self, swap_zero, sub_self, mul_zero, zero_add, eq_comm, sub_eq_zero] at hs
  have hz := H_swap_zero (extension_card hq hn) (b ^ n) (values D n) (values (swap D) n)
    (fun _ hx ↦ swap_value D hn hx)
  change H (b ^ n) (val (swap D) n) 0 = _ at hz
  rw [hN n hn, Pi.add_apply, ← hs, add_left_inj] at hz
  rw [← swap_zero, ← hv]
  exact hz

/-- The full corrected conference identity on canonical traces at all points. -/
def Exact (ι : E →+* ℂ) (D G : W) : Prop :=
  ∀ n : ℕ, n ≠ 0 → H ((halfTwist K 2 ι : E) ^ n) (values D n) =
    values G n + fun _ ↦ (halfTwist K 2 ι : E) ^ n * tr (atInfinity D.kummerTwist) n

/-- Existence in both directions. No lower bound on the output rank is used. -/
theorem Conference.exact_pair (hq : q % 4 = 1) (hd : SimplePure ι D)
    (hg : SimplePure ι G) (ht : SimplePure ι T) (h : Conference ι D G)
    (h' : Conference ι (swap D) T) : Exact ι D G ∧ Exact ι G D := by
  refine ⟨(h.swap_equality hq hd hg ht h').2, fun n hn ↦ ?_⟩
  change H (b ^ n) (val G n) = _
  rw [h.reverse hq hn, h.sum hq hd hg ht h' n hn]
  funext x
  simp only [Pi.add_apply, val, values]
  ring

theorem exists_exact_pair (hq : q % 4 = 1) (hd : D.sheaf.IsGeometricallyIrreducible)
    (hw : D.sheaf.IsPunctuallyPureOfWeight ι 0) (hr : 2 ≤ rk D) :
    ∃ G : W, G.sheaf.IsGeometricallyIrreducible ∧ G.sheaf.IsPunctuallyPureOfWeight ι 0 ∧
      Exact ι D G ∧ Exact ι G D := by
  have hs := simplePure_of_geo hd hw
  obtain ⟨G, hg, wg, he⟩ := exists_conference ι hq hd hw (x := basePoint D) hr
  obtain ⟨T, ht, wt, ht'⟩ := exists_conference ι hq (geometric_swap hd) hs.swap.pure
    (x := basePoint (swap D)) (show 2 ≤ rk (swap D) by rwa [rk_swap])
  exact ⟨G, hg, wg, he.exact_pair hq hs (simplePure_of_geo hg wg) (simplePure_of_geo ht wt) ht'⟩

end Compare

end

end Paley.Arithmetic.MellinByConference.Curve
