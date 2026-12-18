/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.NecklaceSealingComplete
public import Paley.Arithmetic.LegendreSymPowerEuler
public import Paley.Arithmetic.LegendreSymPowerIrred
import all Paley.Arithmetic.NecklaceKatzSealing
import all Paley.Arithmetic.NecklaceLocalFourier
import all Paley.Arithmetic.MellinModTwoEuler
import all Paley.Arithmetic.LegendreSymPowerEuler
import all Paley.Arithmetic.NecklaceSealingComplete

/-!
# Flatness along lines for the Legendre sheaf

The trace of the Legendre sheaf at `x ∉ {0, 1}` is `-∑ₜ χ(t (t - 1) (t - x))`. Up to the
sign `χ(-1)` this is the convolution of `χ(t) χ(t - 1)` with the quadratic character,
which is the trace of the first necklace step with `B = {0}`, `y = 1` and the mask `{0}`.
That step is unconditional (`NecklaceLocalFourier.exists_opens` for the start of a
prefix), and its normalized output is flat along lines (`flat_next`). Flatness along lines
is a property of the trace function alone, it ignores values at rational points, and it is
preserved by linear combinations with power-sum coefficients. Undoing the Gauss factor, the
cyclotomic normalization, the constant correction at the origin and the two boundary terms
of the convolution therefore shows that the Legendre trace is flat along lines.

Hence `Sym^0` and `Sym^1` of the Legendre sheaf and all their quadratic mask twists satisfy
`flatLines`, and every forward Fourier partner of them can be presented on an open
containing the multiplicative group. For `Sym^1` the forward and inverse partners of every
mask twist exist by `exists_middleConvolution_geometricallyIrreducible`, so one masked
convolution step from the Legendre sheaf is unconditional, with origin rank at most `2`
and correction and output ranks at most `4` (`exists_step_maskTwist_legendreSheaf`).
`exists_seed_legendreSheaf` is the seed hypothesis of `SymPowerChain.sym 1`.
`LegendreSeedChain` is the chain of masks and normalized middle convolutions started from
`Sym^0` or `Sym^1` with no seed hypothesis; each step is closed by `LegendreSeedChain.step`.

For `s ≥ 2` the same argument does not apply. `Sym^s` of the Legendre sheaf has unipotent
local monodromy of a single Jordan block of size `s + 1` at `0` and at `1` and its negative
at infinity, so its index of rigidity in `GL_{s + 1}` is `3 (s + 1) - (s + 1) ^ 2 < 2`.
Katz's middle convolution and Kummer twists preserve the index of rigidity, and rank one
sheaves have index `2`, so `Sym^s` is not reachable by a necklace chain and its trace is
not a convolution of the kind used here. What is needed is the forward lisseness itself:
a tame middle extension at infinity has Fourier transform lisse on the multiplicative
group (Laumon's local Fourier transform, or a computation of the Euler characteristic of
the Artin–Schreier pullbacks in `sum_fourierTransform_line`), which is not formalized here.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

open AlgebraicGeometry CategoryTheory Limits WeilSheaf

universe u

namespace Paley.Arithmetic.LegendreSeedFlatLines

open TameCurveBound QuadraticGauss QuadraticKummer NecklaceMC FourierGeom
open MellinModTwoEuler NecklaceSealing NecklaceLocalFourier LegendreSheaf LegendreSymPower

local notation "E" => PadicAlgCl 2

attribute [local instance] extensionFintype extensionDecidableEq

section Linear

variable {K : Type u} [Field K] [Fintype K] {ψ : AddChar K E}

local notation "L" n:max => FiniteField.galoisExtension K n

private lemma lineSum_comb (f g : Family K) (a b : ℕ → E) {d : ℕ} (hd : d ≠ 0) (c : L d)
    (n : ℕ) :
    lineSum ψ (fun m x ↦ a m * f m x - b m * g m x) hd c n =
      a (d * n) * lineSum ψ f hd c n - b (d * n) * lineSum ψ g hd c n := by
  simp only [lineSum, FiniteField.fourierTransform, sub_mul, Finset.sum_sub_distrib,
    Finset.mul_sum, mul_assoc]

/-- Flatness along lines is preserved by linear combinations with power-sum coefficients. -/
private lemma flat_comb {f g : Family K} (hf : flatLines ψ f) (hg : flatLines ψ g)
    {a b : ℕ → E} (ha : Series ⊤ a) (hb : Series ⊤ b) :
    flatLines ψ (fun m x ↦ a m * f m x - b m * g m x) := by
  intro d hd c c' hc hc'
  refine (((hf d hd c c' hc hc').mul (ha.dilate (d * ringChar K))).sub
    ((hg d hd c c' hc hc').mul (hb.dilate (d * ringChar K)))).congr fun n _ ↦ ?_
  rw [lineSum_comb, lineSum_comb, mul_assoc d]
  ring

private lemma flat_scale {f : Family K} (hf : flatLines ψ f) {a : ℕ → E} (ha : Series ⊤ a) :
    flatLines ψ (fun m x ↦ a m * f m x) :=
  flat_congr (flat_comb hf hf ha Series.zero) ∅ fun _ _ _ _ ↦ by rw [zero_mul, sub_zero]

private lemma flat_sub {f g : Family K} (hf : flatLines ψ f) (hg : flatLines ψ g) :
    flatLines ψ (fun m x ↦ f m x - g m x) := by
  have h1 : Series ⊤ fun _ ↦ (1 : E) := by
    simpa only [one_pow, mul_one] using Series.term (R := ⊤) 1 one_ne_zero (Subring.mem_top _)
  exact flat_congr (flat_comb hf hg h1 h1) ∅ fun _ _ _ _ ↦ by rw [one_mul, one_mul]

variable [Fact (ringChar K ≠ 2)]

/-- The quadratic character of a shifted coordinate is flat along lines. -/
private lemma flat_shift (hψ : ψ ≠ 1) (a : K) : flatLines ψ (shift a) := by
  classical
  let f : Family K := fun n x ↦ mult {a} n x * (mult {a} n x * 1)
  have hf : Expansion f := (Expansion.one.mult_mul _).mult_mul _
  have hl : flatLines ψ f := flat_congr (flat_one hψ) {a} fun n _ x hx ↦ by
    simp only [f, mul_one, ← pow_two, mult_good hx]
  have hz (n : ℕ) (x : L n) (hx : ¬ Good {a} x) : f n x = 0 := by
    simp [f, mult_bad hx]
  refine flat_congr (flat_mask hψ hf hl {a} hz) ∅ fun n _ x _ ↦ ?_
  simp only [f, mult, Finset.prod_singleton, mul_one]
  by_cases hx : x = algebraMap K _ a
  · simp [shift, hx, NecklaceSealing.sign_zero]
  · rw [← mul_assoc, ← pow_two, show shift a n x ^ 2 = 1 from
      sign_square _ (sub_ne_zero.mpr hx), one_mul]

end Linear

section Legendre

variable {K : Type u} [Field K] [Finite K]

local notation "L" n:max => FiniteField.galoisExtension K n

/-- The Legendre sum `∑ₜ χ(t (t - 1) (t - x))` is `χ(-1)` times the convolution of
`χ(t) χ(t - 1)` with the quadratic character. -/
private lemma legSum_eq {n : ℕ} (x : L n) :
    (LegendreSymEuler.legSum x : E) =
      signAt (-1 : L n) * ∑ t, signAt t * signAt (t - 1) * signAt (x - t) := by
  unfold LegendreSymEuler.legSum LegendreSymEuler.cubic
  rw [Int.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [show t - x = -1 * (x - t) by ring]
  simp only [map_mul, Int.cast_mul, signAt]
  ring

end Legendre

section First

variable {K : Type u} [Field K] [Fintype K] [DecidableEq K] [Fact (ringChar K ≠ 2)]
  {ψ : AddChar K E}

local notation "L" n:max => FiniteField.galoisExtension K n

omit [Fintype K] [Fact (ringChar K ≠ 2)] in
private lemma one_mem_base : (1 : K) ∈ (insert 1 {0} : Finset K) := Finset.mem_insert_self _ _

omit [Fintype K] [Fact (ringChar K ≠ 2)] in
private lemma zero_subset_base : ({0} : Finset K) ⊆ insert 1 {0} := Finset.subset_insert _ _

/-- The input of the first necklace step with `B = {0}` and `y = 1`: the
Kummer sheaf of `x - 1` twisted by the quadratic mask at `0`, so that its trace
at a point `t ∉ {0, 1}` is `χ(t) χ(t - 1)`. -/
private abbrev seedInput : LisseOnDenseOpen K 2 :=
  firstInput (zero_subset_base (K := K)) one_mem_base

private lemma seed_trace {n : ℕ} (hn : n ≠ 0) (t : L n) (h₀ : t ≠ 0) (h₁ : t ≠ 1) :
    (seedInput (K := K)).directImage.affineLineTraceFunction n t =
      signAt t * signAt (t - 1) := by
  classical
  have ht : Good (insert 1 {0} : Finset K) t := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · rwa [map_one]
    · rw [Finset.mem_singleton.mp ha, map_zero]
      exact h₀
  let y := (puncturedAffineLinePointsEquiv K (insert 1 {0}) (L n)).symm ⟨t, ht⟩
  have hy : (puncturedAffineLinePointsEquiv K (insert 1 {0}) (L n) y).val = t :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have e := direct_trace (F := maskTwistOnPunctured _ _ zero_subset_base
    (shiftKummerOnPunctured K 2 _ 1 one_mem_base))
    (isLisse_maskTwistOnPunctured _ _ zero_subset_base
      (isLisse_shiftKummerOnPunctured K 2 _ 1 one_mem_base)) n y
  rw [hy] at e
  refine e.trans ?_
  rw [maskTwistOnPunctured, KatzMC.traceFunction_kummerTwist]
  refine (congrArg₂ (· * ·)
    (traceFunction_maskKummerOnPunctured_extension K 2 _ _ zero_subset_base hn y)
    (traceFunction_shiftKummerOnPunctured_extension K 2 _ 1 one_mem_base hn y)).trans ?_
  simp only [hy, Finset.prod_singleton, map_zero, map_one, sub_zero]
  rfl

omit [Fact (ringChar K ≠ 2)] in
private lemma kappa_ne_zero :
    (quadraticChar K (-1) : E) * (Nat.card K : E) ≠ 0 :=
  mul_ne_zero (by
    rcases quadraticChar_dichotomy (neg_ne_zero.mpr (one_ne_zero' K)) with h | h <;> simp [h])
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne')

private lemma gauss_sq (hψ : ψ ≠ 1) {g : ℕ → E}
    (he : ∀ n : ℕ, n ≠ 0 → g n = quadGaussSum (ψ.compTrace (L n))⁻¹) {n : ℕ} (hn : n ≠ 0) :
    g n * g n = ((quadraticChar K (-1) : E) * (Nat.card K : E)) ^ n := by
  classical
  have hk : ringChar (L n) ≠ 2 := by rw [← Algebra.ringChar_eq K]; exact Fact.out
  rw [he n hn, ← pow_two, quadGaussSum_sq hk (inv_ne_one.mpr (AddChar.compTrace_ne_one hψ)),
    ← Nat.card_eq_fintype_card, FiniteField.nat_card_galoisExtension K n hn, Nat.cast_pow,
    ← show _ = (quadraticChar (L n) (-1) : E) from (scalar_sign (k := K) n hn).symm]
  exact (mul_pow _ _ _).symm

/-- The first necklace step is unconditional, and its normalized output is flat along
lines. Undoing the Gauss factor, the normalization and the correction at the origin, the
convolution of the seed trace with the quadratic character is flat along lines. -/
private lemma flat_conv_seed (hψ : ψ ≠ 1) :
    flatLines ψ (conv (seedInput (K := K)).directImage.affineLineTraceFunction) := by
  have hy : (1 : K) ∉ ({0} : Finset K) := by simp
  have hZ : ∀ _ : Fin 2, ({0} : Finset K).Nonempty ∧ ({0} : Finset K) ⊆ {0} :=
    fun _ ↦ ⟨Finset.singleton_nonempty _, subset_rfl⟩
  obtain ⟨P, ho, hp, G, hg, hi⟩ := exists_opens (Prefix.start (ψ := ψ) (B := {0})
    (hk := le_refl 2) (Z := fun _ ↦ {0}) (y := 1) (hy := hy) (hZ := hZ)) hψ
  have hp' : (seedInput (K := K)).IsFourierPartner ψ P := hp
  let u := cyclotomicUnit K 2
  have hW := flat_next hψ (hg.constantTwist (b := u)) hi ho (Iso.refl _)
  obtain ⟨g, hgs, hge⟩ := gauss_series (k := K) ψ
  have hc : Series ⊤ fun n ↦ P.kummerTwist.directImage.affineLineTraceFunction n 0 := by
    simpa only [map_zero] using rational_series P.kummerTwist.directImage 0
  let κ := (quadraticChar K (-1) : E) * (Nat.card K : E)
  have hκ : κ ≠ 0 := kappa_ne_zero
  have hk : Series ⊤ fun n ↦ 1 * κ⁻¹ ^ n := Series.term 1 (inv_ne_zero hκ) trivial
  have hu : Series ⊤ fun n ↦ 1 * (u : E)⁻¹ ^ n := Series.term 1 (inv_ne_zero u.ne_zero) trivial
  have ha := mul_series (mul_series hk hgs) hu
  have hb := (mul_series (mul_series hk hgs) hc).scale (-1)
  refine flat_congr (flat_comb hW (flat_one hψ) ha hb) (insert 1 {0}) fun n hn x hx ↦ ?_
  let y := (puncturedAffineLinePointsEquiv K (insert 1 {0}) (L n)).symm ⟨x, hx⟩
  have hy' : (puncturedAffineLinePointsEquiv K (insert 1 {0}) (L n) y).val = x :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have e₁ := direct_trace (hg.constantTwist (b := u)) n y
  have e₂ := direct_trace hg n y
  rw [hy', traceFunction_constantTwist] at e₁
  rw [hy'] at e₂
  have hm : quadGaussSum (ψ.compTrace (L n))⁻¹ *
      conv (seedInput (K := K)).directImage.affineLineTraceFunction n x -
      P.kummerTwist.directImage.affineLineTraceFunction n 0 =
      (puncturedDatum _ G hg).directImage.affineLineTraceFunction n x := by
    rw [KatzMC.affineLineTraceFunction_middleConvolution_eq_sub hp' hi hn,
      fourierTransform_mul_quadraticChar_fourierTransform_galoisExtension Fact.out,
      gm_correction ho _ hn]
    rfl
  rw [e₁, ← e₂, ← hm, ← hge n hn]
  have hU : (u : E)⁻¹ ^ n * (u : E) ^ n = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ u.ne_zero, one_pow]
  have hK : κ⁻¹ ^ n * κ ^ n = 1 := by rw [← mul_pow, inv_mul_cancel₀ hκ, one_pow]
  have hs := gauss_sq hψ hge hn
  linear_combination
    (κ⁻¹ ^ n * g n * (g n * conv (seedInput (K := K)).directImage.affineLineTraceFunction n x -
      P.kummerTwist.directImage.affineLineTraceFunction n 0)) * hU +
    (κ⁻¹ ^ n * conv (seedInput (K := K)).directImage.affineLineTraceFunction n x) * hs +
    conv (seedInput (K := K)).directImage.affineLineTraceFunction n x * hK

private lemma conv_seed_eq {n : ℕ} (hn : n ≠ 0) (x : L n) :
    conv (seedInput (K := K)).directImage.affineLineTraceFunction n x -
      (seedInput (K := K)).directImage.affineLineTraceFunction n (algebraMap K _ 0) *
        shift 0 n x -
      (seedInput (K := K)).directImage.affineLineTraceFunction n (algebraMap K _ 1) *
        shift 1 n x =
      ∑ t, signAt t * signAt (t - 1) * signAt (x - t) := by
  let D := (seedInput (K := K)).directImage.affineLineTraceFunction n
  have key := Fintype.sum_eq_add
    (f := fun t ↦ D t * signAt (x - t) - signAt t * signAt (t - 1) * signAt (x - t)) 0 1
    zero_ne_one (fun t ht ↦ by
      simp only [D]
      rw [seed_trace hn t ht.1 ht.2, sub_self])
  rw [Finset.sum_sub_distrib] at key
  simp only [shift, map_zero, map_one, conv, sub_zero, sub_self, NecklaceSealing.sign_zero,
    zero_mul, mul_zero] at key ⊢
  linear_combination key

omit [DecidableEq K] in
/-- The Legendre trace `-∑ₜ χ(t (t - 1) (t - x))` is flat along lines. -/
private lemma flat_legendre (hψ : ψ ≠ 1) :
    flatLines ψ (fun n (x : L n) ↦ -(LegendreSymEuler.legSum x : E)) := by
  classical
  let D := (seedInput (K := K)).directImage
  have h1 : Series ⊤ fun _ ↦ (1 : E) := by
    simpa only [one_pow, mul_one] using Series.term (R := ⊤) 1 one_ne_zero (Subring.mem_top _)
  have hl := flat_comb (flat_comb (flat_conv_seed hψ) (flat_shift hψ 0) h1
    (rational_series D 0)) (flat_shift hψ 1) h1 (rational_series D 1)
  have hχ : (quadraticChar K (-1) : E) ≠ 0 := by
    rcases quadraticChar_dichotomy (neg_ne_zero.mpr (one_ne_zero' K)) with h | h <;> simp [h]
  refine flat_congr (flat_scale hl (Series.term (-1) hχ trivial)) ∅ fun n hn x _ ↦ ?_
  rw [← scalar_sign (k := K) n hn, legSum_eq, ← conv_seed_eq hn]
  ring

end First

section Seed

open MvPolynomial

variable {K : Type u} [Field K] [Finite K]

local notation "L" n:max => FiniteField.galoisExtension K n

/-- The cubic `t (t - 1) (t - x)`, with `x` the coordinate `none`. -/
private def cubicPoly : MvPolynomial (Option PUnit.{u + 1}) K :=
  X (some PUnit.unit) * (X (some PUnit.unit) - 1) * (X (some PUnit.unit) - X none)

private lemma expansion_legendre :
    Expansion (fun n (x : L n) ↦ -(LegendreSymEuler.legSum x : E)) := by
  refine ((Expansion.one.sub Expansion.one).sub (Expansion.basic cubicPoly)).congr ?_
  intro n _ x
  rw [sub_self, zero_sub]
  unfold atom LegendreSymEuler.legSum
  rw [Int.cast_sum, ← (Equiv.funUnique PUnit.{u + 1} (L n)).symm.sum_comp]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp [cubicPoly, consPoint, signAt, LegendreSymEuler.cubic]

variable [Fact (ringChar K ≠ 2)]

private lemma direct_seed (s : ℕ) {n : ℕ} (hn : n ≠ 0) (y) :
    (legendreSymPower K 2 s).traceFunction n y = symTrace
      (-(LegendreSymEuler.legSum (puncturedAffineLinePointsEquiv K (punctures K) (L n) y).val : E))
      ((Nat.card K : E) ^ n) s := by
  let := Fintype.ofFinite K
  let e := puncturedAffineLinePointsEquiv K (punctures K) (L n)
  obtain ⟨⟨a, ha⟩, rfl⟩ := e.symm.surjective y
  rw [Equiv.apply_symm_apply, LegendreSymEuler.trace_sym K s hn a ha,
    LegendreSymEuler.card_extension K hn, Nat.cast_pow, Nat.card_eq_fintype_card]

/-- `Sym^0` and `Sym^1` of the Legendre sheaf have character sum expansions. -/
private lemma regular_seed {s : ℕ} (hs : s ≤ 1) :
    RegularExpansion (punctures K) (legendreSymPower K 2 s) := by
  obtain rfl | rfl : s = 0 ∨ s = 1 := by omega
  · exact ⟨_, Expansion.one, fun n hn y ↦ direct_seed 0 hn y⟩
  · exact ⟨_, expansion_legendre, fun n hn y ↦ direct_seed 1 hn y⟩

end Seed

section Flat

variable {K : Type u} [Field K] [Fintype K] [Fact (ringChar K ≠ 2)] {ψ : AddChar K E}

local notation "L" n:max => FiniteField.galoisExtension K n

/-- `Sym^0` and `Sym^1` of the Legendre sheaf are flat along lines, with no hypothesis
on their Fourier transforms. -/
private lemma flat_seed (hψ : ψ ≠ 1) {s : ℕ} (hs : s ≤ 1) :
    flatLines ψ (puncturedDatum _ _
      (isLisse_legendreSymPower K 2 s)).directImage.affineLineTraceFunction := by
  classical
  have h : flatLines ψ fun n (x : L n) ↦
      symTrace (-(LegendreSymEuler.legSum x : E)) ((Nat.card K : E) ^ n) s := by
    obtain rfl | rfl : s = 0 ∨ s = 1 := by omega
    · exact flat_one hψ
    · exact flat_legendre hψ
  refine flat_congr h (punctures K) fun n hn x hx ↦ ?_
  let y := (puncturedAffineLinePointsEquiv K (punctures K) (L n)).symm ⟨x, hx⟩
  have hy : (puncturedAffineLinePointsEquiv K (punctures K) (L n) y).val = x :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have e := direct_trace (isLisse_legendreSymPower K 2 s) n y
  rw [hy] at e
  rw [e, direct_seed s hn y, hy]

end Flat

section Consequences

variable {K : Type u} [Field K] [Fintype K] [Fact (ringChar K ≠ 2)] {ψ : AddChar K E}

local notation "Y" => puncturedAffineLine K (punctures K)

omit [Fintype K] [Fact (ringChar K ≠ 2)] in
private lemma card_punctures : (punctures K).card = 2 := by
  simp [punctures]

private lemma bounds_of_regular {F : WeilSheaf K 2 Y} {hF : F.IsLisse} (hψ : ψ ≠ 1)
    (hv : RegularExpansion (punctures K) F)
    (hc : ∃ r : ℕ, (∀ z, Module.finrank E (F.stalk z).carrier = r) ∧
      compactlySupportedEulerChar F = -(r : ℤ)) {r : ℕ}
    (hr : ∀ z, Module.finrank E (F.stalk z).carrier = r) {P : LisseOnDenseOpen K 2}
    {G : WeilSheaf K 2 Y} {hG : G.IsLisse}
    (hp : (puncturedDatum _ F hF).IsFourierPartner ψ P)
    (ho : (gmOpen K : Set _) ⊆ Set.range P.j.base)
    (hi : P.kummerTwist.IsFourierPartner ψ⁻¹ (puncturedDatum _ G hG)) :
    Module.finrank E (P.directImage.stalk (affineLine.origin K)).carrier ≤ r ∧
      correctionRank P ≤ 2 * r ∧ ∀ z, Module.finrank E (G.stalk z).carrier ≤ 2 * r := by
  obtain ⟨r', hr', hχ⟩ := hc
  obtain ⟨z₀, hz₀⟩ := (Y ↘ Spec (.of K)).exists_mem_finitePoints
  have hrr : r' = r := (hr' ⟨z₀, hz₀⟩).symm.trans (hr ⟨z₀, hz₀⟩)
  subst hrr
  have he := compactlySupportedEulerChar_puncturedAffineLine F
  have hd := eulerChar_directImage_fourierPartner hp
  have hs : 0 ≤ ∑ a ∈ punctures K,
      (rationalStalkRank ((lowerStar (puncturedAffineLineIncl K (punctures K))).obj F) a : ℤ) :=
    Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have h₀ : Module.finrank E (P.directImage.stalk (affineLine.origin K)).carrier ≤ r' := by
    change compactlySupportedEulerChar (puncturedDatum _ F hF).directImage = _ at hd
    change _ = compactlySupportedEulerChar (puncturedDatum _ F hF).directImage - _ at he
    omega
  have hb (z : (puncturedAffineLine K (punctures K)).finitePoints) :=
    rank_open hv hψ hp hi ho z
  refine ⟨h₀, ?_, fun z ↦ ?_⟩
  · rw [correctionRank_eq_finrank_origin ho]
    have := hb ⟨z₀, hz₀⟩
    unfold originRank at this
    rw [hr'] at this
    omega
  · have := hb z
    unfold originRank at this
    rw [hr'] at this
    omega

omit [Fintype K] in
private lemma masked_seed [Finite K] {s : ℕ} (hs : s ≤ 1) (Z : Finset K) (hZ : Z ⊆ punctures K) :
    RegularExpansion (punctures K) (maskTwistOnPunctured _ Z hZ (legendreSymPower K 2 s)) ∧
      ∃ r : ℕ, (∀ z, Module.finrank E
        ((maskTwistOnPunctured _ Z hZ (legendreSymPower K 2 s)).stalk z).carrier = r) ∧
        compactlySupportedEulerChar (maskTwistOnPunctured _ Z hZ (legendreSymPower K 2 s)) =
          -(r : ℤ) := by
  obtain ⟨he, hc⟩ := (regular_seed hs).masked hZ
  refine ⟨he, s + 1, fun z ↦ ?_, ?_⟩
  · exact (finrank_stalk_maskTwistOnPunctured _ _ _ _ z).trans
      (finrank_stalk_legendreSymPower K 2 s z)
  · rw [hc, LegendreSymEuler.eulerChar_legendreSymPower_two]
    push_cast
    ring

private lemma flat_masked_seed (hψ : ψ ≠ 1) {s : ℕ} (hs : s ≤ 1) (Z : Finset K)
    (hZ : Z ⊆ punctures K) :
    flatLines ψ (maskedDatum _ Z hZ _
      (isLisse_legendreSymPower K 2 s)).directImage.affineLineTraceFunction :=
  flat_masked hψ hZ _ (regular_seed hs) (flat_seed hψ hs)

/-- Forward lisseness for `Sym^0` and `Sym^1` of the Legendre sheaf, with no seed
hypothesis: every forward Fourier partner of the sheaf can be presented on an open
containing the multiplicative group, with the same middle extension. -/
theorem exists_forward_legendreSymPower (hψ : ψ ≠ 1) {s : ℕ} (hs : s ≤ 1)
    {P : LisseOnDenseOpen K 2}
    (hp : (puncturedDatum _ _ (isLisse_legendreSymPower K 2 s)).IsFourierPartner ψ P) :
    ∃ Q : LisseOnDenseOpen K 2, (gmOpen K : Set _) ⊆ Set.range Q.j.base ∧
      (puncturedDatum _ _ (isLisse_legendreSymPower K 2 s)).IsFourierPartner ψ Q ∧
      Nonempty (Q.directImage ≅ P.directImage) := by
  obtain ⟨a, ha⟩ := (P.U ↘ Spec (.of K)).exists_mem_finitePoints
  obtain ⟨Q, hq, ⟨e⟩⟩ := exists_presentation_of_full_rank P (gmOpen K) ⟨a, ha⟩
    (fun x hx ↦ full_of_flat hp (flat_seed hψ hs) x hx _)
  exact ⟨Q, hq, change_partner hp e, ⟨e⟩⟩

/-- Forward lisseness for every quadratic mask twist of `Sym^0` and `Sym^1` of the
Legendre sheaf, with no seed hypothesis. -/
theorem exists_forward_maskTwist_legendreSymPower (hψ : ψ ≠ 1) {s : ℕ} (hs : s ≤ 1)
    (Z : Finset K) (hZ : Z ⊆ punctures K) {P : LisseOnDenseOpen K 2}
    (hp : (maskedDatum _ Z hZ _ (isLisse_legendreSymPower K 2 s)).IsFourierPartner ψ P) :
    ∃ Q : LisseOnDenseOpen K 2, (gmOpen K : Set _) ⊆ Set.range Q.j.base ∧
      (maskedDatum _ Z hZ _ (isLisse_legendreSymPower K 2 s)).IsFourierPartner ψ Q ∧
      Nonempty (Q.directImage ≅ P.directImage) := by
  obtain ⟨a, ha⟩ := (P.U ↘ Spec (.of K)).exists_mem_finitePoints
  obtain ⟨Q, hq, ⟨e⟩⟩ := exists_presentation_of_full_rank P (gmOpen K) ⟨a, ha⟩
    (fun x hx ↦ full_of_flat hp (flat_masked_seed hψ hs Z hZ) x hx _)
  exact ⟨Q, hq, change_partner hp e, ⟨e⟩⟩

/-- One complete masked convolution step from `Sym^0` or `Sym^1` of the Legendre sheaf,
given only some forward and some inverse partner: the forward partner can be taken lisse
on the multiplicative group, the inverse transform is lisse on `Y`, the origin rank is at
most `s + 1`, the correction rank and the output rank are at most `2 (s + 1)`, and the
step is a necklace step of rank `s + 1`. -/
theorem exists_step_maskTwist_legendreSymPower (hψ : ψ ≠ 1) {s : ℕ} (hs : s ≤ 1)
    (Z : Finset K) (hZ : Z ⊆ punctures K) {P W : LisseOnDenseOpen K 2}
    (hp : (maskedDatum _ Z hZ _ (isLisse_legendreSymPower K 2 s)).IsFourierPartner ψ P)
    (hi : P.kummerTwist.IsFourierPartner ψ⁻¹ W) :
    ∃ (Q : LisseOnDenseOpen K 2) (G : WeilSheaf K 2 Y) (hG : G.IsLisse),
      (gmOpen K : Set _) ⊆ Set.range Q.j.base ∧
      (maskedDatum _ Z hZ _ (isLisse_legendreSymPower K 2 s)).IsFourierPartner ψ Q ∧
      Q.kummerTwist.IsFourierPartner ψ⁻¹ (puncturedDatum _ G hG) ∧
      Module.finrank E (Q.directImage.stalk (affineLine.origin K)).carrier ≤ s + 1 ∧
      correctionRank Q ≤ 2 * (s + 1) ∧
      (∀ z, Module.finrank E (G.stalk z).carrier ≤ 2 * (s + 1)) ∧
      Nonempty (NecklaceKatzStep ψ (punctures K) Z hZ (legendreSymPower K 2 s)
        (G.constantTwist (cyclotomicUnit K 2)) (isLisse_legendreSymPower K 2 s) (s + 1)) := by
  obtain ⟨Q, ho, hq, ⟨e⟩⟩ := exists_forward_maskTwist_legendreSymPower hψ hs Z hZ hp
  obtain ⟨f⟩ := twist_iso e.symm ho
  have hi' : Q.kummerTwist.IsFourierPartner ψ⁻¹ W :=
    ⟨(fourierTransform ψ⁻¹).mapIso (toShiftedComplex.mapIso f.symm) ≪≫ hi.some⟩
  obtain ⟨hv, hc⟩ := masked_seed hs Z hZ
  obtain ⟨G, hG, hg⟩ := exists_punctured_partner hi' _
    (NecklaceSealingComplete.full_output hψ hv hq hi' ho)
  have hb := bounds_of_regular hψ hv hc (fun z ↦ (finrank_stalk_maskTwistOnPunctured _ _ _ _
    z).trans (finrank_stalk_legendreSymPower K 2 s z)) hq ho hg
  exact ⟨Q, G, hG, ho, hq, hg, hb.1, hb.2.1, hb.2.2,
    ⟨⟨Q, G, hG, hq, hg, ⟨Iso.refl _⟩, hb.2.1⟩⟩⟩

/-- The seed hypothesis of a symmetric power chain holds for the Legendre sheaf `Sym^1`
with no assumption: it has a forward Fourier partner presented on an open containing the
multiplicative group. This is the hypothesis of `SymPowerChain.sym 1`. -/
theorem exists_seed_legendreSheaf (hψ : ψ ≠ 1) :
    ∃ P : LisseOnDenseOpen K 2, (gmOpen K : Set _) ⊆ Set.range P.j.base ∧
      (puncturedDatum _ _ (isLisse_legendreSymPower K 2 1)).IsFourierPartner ψ P := by
  obtain ⟨ι⟩ := PadicAlgCl.nonempty_ringHom_complex 2
  obtain ⟨z, hz⟩ := (Y ↘ Spec (.of K)).exists_mem_finitePoints
  have hr : 2 ≤ Module.finrank E
      ((puncturedDatum _ _ (isLisse_legendreSymPower K 2 1)).sheaf.stalk ⟨z, hz⟩).carrier :=
    (finrank_stalk_legendreSymPower K 2 1 _).ge
  obtain ⟨P, -, hp, -⟩ := exists_middleConvolution_geometricallyIrreducible
    (D := puncturedDatum _ _ (isLisse_legendreSymPower K 2 1)) hψ
    (LegendreSymIrred.isGeometricallyIrreducible_legendreSymPower K 2 1) hr
    (isPunctuallyPureOfWeight_legendreSymPower K 2 ι 1)
  obtain ⟨Q, ho, hq, -⟩ := exists_forward_legendreSymPower hψ le_rfl hp
  exact ⟨Q, ho, hq⟩

/-- The masked convolution step from the Legendre sheaf `Sym^1` is unconditional: both
Fourier partners exist, the forward partner is lisse on the multiplicative group, the
inverse transform is lisse on `Y`, the origin rank is at most `2`, the correction rank
and the output rank are at most `4`, and the step is a necklace step of rank `2`. -/
theorem exists_step_maskTwist_legendreSheaf (hψ : ψ ≠ 1) (Z : Finset K)
    (hZ : Z ⊆ punctures K) :
    ∃ (Q : LisseOnDenseOpen K 2) (G : WeilSheaf K 2 Y) (hG : G.IsLisse),
      (gmOpen K : Set _) ⊆ Set.range Q.j.base ∧
      (maskedDatum _ Z hZ _ (isLisse_legendreSymPower K 2 1)).IsFourierPartner ψ Q ∧
      Q.kummerTwist.IsFourierPartner ψ⁻¹ (puncturedDatum _ G hG) ∧
      Module.finrank E (Q.directImage.stalk (affineLine.origin K)).carrier ≤ 2 ∧
      correctionRank Q ≤ 4 ∧ (∀ z, Module.finrank E (G.stalk z).carrier ≤ 4) ∧
      Nonempty (NecklaceKatzStep ψ (punctures K) Z hZ (legendreSymPower K 2 1)
        (G.constantTwist (cyclotomicUnit K 2)) (isLisse_legendreSymPower K 2 1) 2) := by
  obtain ⟨ι⟩ := PadicAlgCl.nonempty_ringHom_complex 2
  obtain ⟨z, hz⟩ := (Y ↘ Spec (.of K)).exists_mem_finitePoints
  have hr : 2 ≤ Module.finrank E
      ((maskedDatum _ Z hZ _ (isLisse_legendreSymPower K 2 1)).sheaf.stalk ⟨z, hz⟩).carrier :=
    ((finrank_stalk_maskTwistOnPunctured _ _ _ _ _).trans
      (finrank_stalk_legendreSymPower K 2 1 _)).ge
  obtain ⟨P, W, hp, -, -, -, -, hi, -⟩ := exists_middleConvolution_geometricallyIrreducible
    (D := maskedDatum _ Z hZ _ (isLisse_legendreSymPower K 2 1)) hψ
    (isGeometricallyIrreducible_maskTwistOnPunctured _ _ _
      (LegendreSymIrred.isGeometricallyIrreducible_legendreSymPower K 2 1)) hr
    (isPunctuallyPureOfWeight_maskTwistOnPunctured _ _ _
      (isPunctuallyPureOfWeight_legendreSymPower K 2 ι 1))
  exact exists_step_maskTwist_legendreSymPower hψ le_rfl Z hZ hp hi

end Consequences

section Chain

variable {K : Type u} [Field K] [Fintype K] [Fact (ringChar K ≠ 2)] {ψ : AddChar K E}

local notation "Y" => puncturedAffineLine K (punctures K)

/-- The sheaves on `Y` reached from `Sym^0` or `Sym^1` of the Legendre sheaf by quadratic
masks at `0` and `1` and normalized middle convolutions. Unlike a chain starting from a
higher symmetric power, the start needs no hypothesis on a forward Fourier partner. Each
convolution step is given by a forward partner lisse on the multiplicative group and an
inverse partner presented on `Y`. -/
inductive LegendreSeedChain (ψ : AddChar K E) : (F : WeilSheaf K 2 Y) → F.IsLisse → Prop
  | sym (s : ℕ) (hs : s ≤ 1) :
      LegendreSeedChain ψ (legendreSymPower K 2 s) (isLisse_legendreSymPower K 2 s)
  | mask {F : WeilSheaf K 2 Y} {hF : F.IsLisse} (Z : Finset K) (hZ : Z ⊆ punctures K) :
      LegendreSeedChain ψ F hF →
      LegendreSeedChain ψ (maskTwistOnPunctured _ Z hZ F) (isLisse_maskTwistOnPunctured _ Z hZ hF)
  | conv {F : WeilSheaf K 2 Y} {hF : F.IsLisse} {P : LisseOnDenseOpen K 2}
      {G : WeilSheaf K 2 Y} {hG : G.IsLisse} :
      LegendreSeedChain ψ F hF → (puncturedDatum _ F hF).IsFourierPartner ψ P →
      (gmOpen K : Set _) ⊆ Set.range P.j.base →
      P.kummerTwist.IsFourierPartner ψ⁻¹ (puncturedDatum _ G hG) →
      LegendreSeedChain ψ (G.constantTwist (cyclotomicUnit K 2)) hG.constantTwist

private structure Invariant (ψ : AddChar K E) (F : WeilSheaf K 2 Y) (hF : F.IsLisse) :
    Prop where
  exp : RegularExpansion (punctures K) F
  flat : flatLines ψ (puncturedDatum _ F hF).directImage.affineLineTraceFunction
  rank : ∃ r : ℕ, (∀ z, Module.finrank E (F.stalk z).carrier = r) ∧
    compactlySupportedEulerChar F = -(r : ℤ)

private lemma invariant_sym (hψ : ψ ≠ 1) {s : ℕ} (hs : s ≤ 1) :
    Invariant ψ (legendreSymPower K 2 s) (isLisse_legendreSymPower K 2 s) :=
  ⟨regular_seed hs, flat_seed hψ hs,
    ⟨s + 1, fun z ↦ finrank_stalk_legendreSymPower K 2 s z, by
      rw [LegendreSymEuler.eulerChar_legendreSymPower_two K s]
      push_cast
      ring⟩⟩

private lemma invariant_mask (hψ : ψ ≠ 1) {F : WeilSheaf K 2 Y} {hF : F.IsLisse}
    (h : Invariant ψ F hF) (Z : Finset K) (hZ : Z ⊆ punctures K) :
    Invariant ψ (maskTwistOnPunctured _ Z hZ F) (isLisse_maskTwistOnPunctured _ Z hZ hF) := by
  obtain ⟨he, hc⟩ := h.exp.masked hZ
  obtain ⟨r, hr, hχ⟩ := h.rank
  exact ⟨he, flat_masked hψ hZ hF h.exp h.flat,
    ⟨r, fun z ↦ (finrank_stalk_maskTwistOnPunctured _ _ _ _ z).trans (hr z), hc.trans hχ⟩⟩

private lemma invariant_conv (hψ : ψ ≠ 1) {F : WeilSheaf K 2 Y} {hF : F.IsLisse}
    (h : Invariant ψ F hF) {P : LisseOnDenseOpen K 2} {G : WeilSheaf K 2 Y}
    {hG : G.IsLisse} (hp : (puncturedDatum _ F hF).IsFourierPartner ψ P)
    (ho : (gmOpen K : Set _) ⊆ Set.range P.j.base)
    (hi : P.kummerTwist.IsFourierPartner ψ⁻¹ (puncturedDatum _ G hG)) :
    Invariant ψ (G.constantTwist (cyclotomicUnit K 2)) hG.constantTwist := by
  obtain ⟨r, hr, hχ⟩ := h.rank
  have hg : RegularExpansion (punctures K) G :=
    RegularExpansion.of_direct hG ((h.exp.direct hF).middle hp hi ho)
  obtain ⟨z₀, hz₀⟩ := (Y ↘ Spec (.of K)).exists_mem_finitePoints
  have hb (z : (puncturedAffineLine K (punctures K)).finitePoints) := rank_open h.exp hψ hp hi ho z
  refine ⟨hg.normalize _, flat_next hψ hG.constantTwist hi ho (Iso.refl _),
    ⟨Module.finrank E (G.stalk ⟨z₀, hz₀⟩).carrier, fun z ↦ ?_, ?_⟩⟩
  · rw [normalized_rank (Iso.refl _) z]
    have h₁ := hb z
    have h₂ := hb ⟨z₀, hz₀⟩
    rw [hr] at h₁ h₂
    omega
  · have he := propagate_euler h.exp hψ hp hi ho ⟨z₀, hz₀⟩
      (by rw [hχ, hr, card_punctures]; ring)
    rw [card_punctures] at he
    refine (TameEulerChar.eulerChar_constantTwist _ _).trans (he.trans ?_)
    ring

private lemma LegendreSeedChain.invariant (hψ : ψ ≠ 1) {F : WeilSheaf K 2 Y} {hF : F.IsLisse}
    (h : LegendreSeedChain ψ F hF) : Invariant ψ F hF := by
  induction h with
  | sym s hs => exact invariant_sym hψ hs
  | mask Z hZ _ ih => exact invariant_mask hψ ih Z hZ
  | conv _ hp ho hi ih => exact invariant_conv hψ ih hp ho hi

namespace LegendreSeedChain

variable {F : WeilSheaf K 2 (puncturedAffineLine K (punctures K))} {hF : F.IsLisse}

/-- Every sheaf in the chain has constant rank and the Euler characteristic of a
tame sheaf of that rank with two punctures. -/
theorem exists_rank_eulerChar (hψ : ψ ≠ 1) (h : LegendreSeedChain ψ F hF) :
    ∃ r : ℕ, (∀ z, Module.finrank E (F.stalk z).carrier = r) ∧
      compactlySupportedEulerChar F = -(r : ℤ) :=
  (h.invariant hψ).rank

/-- Forward lisseness: every forward Fourier partner of a sheaf in the chain can be
presented on an open containing the multiplicative group, with the same middle
extension. -/
theorem exists_forward (hψ : ψ ≠ 1) (h : LegendreSeedChain ψ F hF) {P : LisseOnDenseOpen K 2}
    (hp : (puncturedDatum _ F hF).IsFourierPartner ψ P) :
    ∃ Q : LisseOnDenseOpen K 2, (gmOpen K : Set _) ⊆ Set.range Q.j.base ∧
      (puncturedDatum _ F hF).IsFourierPartner ψ Q ∧ Nonempty (Q.directImage ≅ P.directImage) := by
  obtain ⟨a, ha⟩ := (P.U ↘ Spec (.of K)).exists_mem_finitePoints
  obtain ⟨Q, hq, ⟨e⟩⟩ := exists_presentation_of_full_rank P (gmOpen K) ⟨a, ha⟩
    (fun x hx ↦ full_of_flat hp (h.invariant hψ).flat x hx _)
  exact ⟨Q, hq, change_partner hp e, ⟨e⟩⟩

/-- Inverse lisseness: the inverse transform after a forward partner lisse on the
multiplicative group is lisse on the whole of `Y`. -/
theorem exists_output (hψ : ψ ≠ 1) (h : LegendreSeedChain ψ F hF)
    {P W : LisseOnDenseOpen K 2} (hp : (puncturedDatum _ F hF).IsFourierPartner ψ P)
    (ho : (gmOpen K : Set _) ⊆ Set.range P.j.base)
    (hi : P.kummerTwist.IsFourierPartner ψ⁻¹ W) :
    ∃ (G : WeilSheaf K 2 Y) (hG : G.IsLisse),
      P.kummerTwist.IsFourierPartner ψ⁻¹ (puncturedDatum _ G hG) :=
  exists_punctured_partner hi _
    (NecklaceSealingComplete.full_output hψ (h.invariant hψ).exp hp hi ho)

/-- Rank bounds for one convolution step: the origin rank of the forward partner is
at most `r`, the correction rank is at most `2 r`, and so is the output rank. -/
theorem rank_bounds (hψ : ψ ≠ 1) (h : LegendreSeedChain ψ F hF) {r : ℕ}
    (hr : ∀ z, Module.finrank E (F.stalk z).carrier = r) {P : LisseOnDenseOpen K 2}
    {G : WeilSheaf K 2 Y} {hG : G.IsLisse}
    (hp : (puncturedDatum _ F hF).IsFourierPartner ψ P)
    (ho : (gmOpen K : Set _) ⊆ Set.range P.j.base)
    (hi : P.kummerTwist.IsFourierPartner ψ⁻¹ (puncturedDatum _ G hG)) :
    Module.finrank E (P.directImage.stalk (affineLine.origin K)).carrier ≤ r ∧
      correctionRank P ≤ 2 * r ∧ ∀ z, Module.finrank E (G.stalk z).carrier ≤ 2 * r :=
  bounds_of_regular hψ (h.invariant hψ).exp (h.invariant hψ).rank hr hp ho hi

/-- Closure under a masked middle convolution step: from any forward partner of a
masked sheaf in the chain and any inverse partner, we obtain a forward partner lisse
on the multiplicative group, an output lisse on `Y` that again lies in the chain,
and the corresponding necklace step. -/
theorem step (hψ : ψ ≠ 1) (h : LegendreSeedChain ψ F hF) {r : ℕ}
    (hr : ∀ z, Module.finrank E (F.stalk z).carrier = r) (Z : Finset K)
    (hZ : Z ⊆ punctures K) {P W : LisseOnDenseOpen K 2}
    (hp : (maskedDatum _ Z hZ F hF).IsFourierPartner ψ P)
    (hi : P.kummerTwist.IsFourierPartner ψ⁻¹ W) :
    ∃ (Q : LisseOnDenseOpen K 2) (G : WeilSheaf K 2 Y) (hG : G.IsLisse),
      (gmOpen K : Set _) ⊆ Set.range Q.j.base ∧
      (maskedDatum _ Z hZ F hF).IsFourierPartner ψ Q ∧
      Q.kummerTwist.IsFourierPartner ψ⁻¹ (puncturedDatum _ G hG) ∧
      LegendreSeedChain ψ (G.constantTwist (cyclotomicUnit K 2)) hG.constantTwist ∧
      Nonempty (NecklaceKatzStep ψ (punctures K) Z hZ F (G.constantTwist (cyclotomicUnit K 2))
        hF r) := by
  have hm := h.mask Z hZ
  obtain ⟨Q, ho, hq, ⟨e⟩⟩ := hm.exists_forward hψ hp
  obtain ⟨f⟩ := twist_iso e.symm ho
  have hi' : Q.kummerTwist.IsFourierPartner ψ⁻¹ W :=
    ⟨(fourierTransform ψ⁻¹).mapIso (toShiftedComplex.mapIso f.symm) ≪≫ hi.some⟩
  obtain ⟨G, hG, hg⟩ := hm.exists_output hψ hq ho hi'
  have hb := hm.rank_bounds hψ
    (fun z ↦ (finrank_stalk_maskTwistOnPunctured _ _ _ _ z).trans (hr z)) hq ho hg
  exact ⟨Q, G, hG, ho, hq, hg, hm.conv hq ho hg, ⟨⟨Q, G, hG, hq, hg, ⟨Iso.refl _⟩, hb.2.1⟩⟩⟩

end LegendreSeedChain

end Chain

end Paley.Arithmetic.LegendreSeedFlatLines
