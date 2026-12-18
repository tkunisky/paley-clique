/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinMixedGeneral
import all Paley.Arithmetic.MellinMixedGeneral
import all Paley.Arithmetic.MellinMixedMiddle
import all Paley.Arithmetic.MellinPhaseAndMixed
import all Paley.Arithmetic.MellinMultConv
import all Paley.Arithmetic.MellinRankBound
import all Paley.Arithmetic.FourierGeometricIrred
import all Paley.Arithmetic.NecklaceKatzSealing
import all Paley.Arithmetic.MellinModTwoEuler
import all Paley.Arithmetic.LegendreIrreducibility

/-!
# The quadratic Mellin band and higher identity traces

For the two quadratic pairings we twist the first Legendre object and take
quadratic middle convolution. The stalk rank gap rules out a rank-one input.
If the last Fourier transform were supported at the origin, inversion would
force a symmetry on squares over every extension. A short sum of powers of
the Jacobi phase contradicts that symmetry on a large enough extension.
The virtual Euler characteristic then gives the exact dimension of the
resulting Frobenius module. This proves `QuadraticBand` with constant four.

At a moving output the twist itself depends on the output. For higher degrees
we instead group equal eigenvalues in the alternating identity trace.
Mellin inversion bounds their moduli by one. Bessel's inequality in the phase
and averaging over extension degrees leave only finitely many exponents with
a root of modulus one. In degree three a positive trigonometric polynomial
eliminates all nonzero exponents from that finite set.

The higher-degree comparison remains open. The last section identifies the
weight bound needed for square-root decay on each tower and gives a sufficient
uniform estimate on the multiplicities left after cancellation.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

open AlgebraicGeometry

namespace Paley.Arithmetic.MellinMultConv

open QuadraticKummer LegendreSymPower MellinSheaf LegendreSheaf TameCurveBound
open WeilSheaf FiniteField QuadraticGauss NecklaceMC FourierGeom MellinModTwoEuler
open NecklaceSealing

variable {K : Type} [Field K] [Fintype K] [Fact (ringChar K ≠ 2)]
  (ι : PadicAlgCl 2 →+* ℂ)

local notation "q" => Fintype.card K
local notation "E" => PadicAlgCl 2
local notation "L" n:max => galoisExtension K n
local notation "sχ" x:max => (quadraticChar _ x : E)
local notation "χ" => MulChar.ringHomComp (quadraticChar K) (Int.castRingHom ℂ)
attribute [local instance] extensionFintype extensionDecidableEq

section Detection

open Polynomial Chebyshev

private lemma energy {I : Type} (s : Finset I) (f : Fin 32 → I → ℂ)
    (h : ∀ a b, (∑ x ∈ s, (f a x * star (f b x)).re) ≤
      (if b = a then (s.card : ℝ) else 0) + s.card / 64) :
    ∑ x ∈ s, ‖∑ a, f a x‖ ^ 2 ≤ 48 * (s.card : ℝ) := by
  have ht (x : I) : ‖∑ a, f a x‖ ^ 2 =
      ∑ a, ∑ b, (f a x * star (f b x)).re := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.ofReal_re (Complex.normSq _),
      ← Complex.mul_conj]
    simp only [map_sum, Finset.sum_mul, Finset.mul_sum, Complex.re_sum,
      Complex.star_def]
    rw [Finset.sum_comm]
  simp_rw [ht]
  rw [Finset.sum_comm]
  refine le_trans (b := ∑ _ : Fin 32, ((s.card : ℝ) + 32 * (s.card / 64))) ?_ ?_
  · refine Finset.sum_le_sum fun a _ ↦ ?_
    rw [Finset.sum_comm]
    simpa only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      using Finset.sum_le_sum (s := Finset.univ) fun b _ ↦ h a b
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact le_of_eq (by ring)

private lemma energy_lower {I : Type} (s : Finset I) (a b : I → ℂ)
    (ha : ∀ i, starRingEnd ℂ (a i) = a i) (hb : ∀ i, starRingEnd ℂ (b i) = b i)
    (h₁ : ‖∑ i ∈ s, (a i ^ 2 - 1)‖ ≤ s.card / (8 : ℝ))
    (h₂ : ‖∑ i ∈ s, (b i ^ 2 - 1)‖ ≤ s.card / (8 : ℝ))
    (h₃ : ‖∑ i ∈ s, a i * b i‖ ≤ s.card / (8 : ℝ)) :
    3 / 2 * (s.card : ℝ) ≤ ∑ i ∈ s, ‖a i - b i‖ ^ 2 := by
  have he (i : I) : ‖a i - b i‖ ^ 2 =
      (a i ^ 2 - 1).re + (b i ^ 2 - 1).re - 2 * (a i * b i).re + 2 := by
    have h : ((‖a i - b i‖ ^ 2 : ℝ) : ℂ) =
        (a i ^ 2 - 1) + (b i ^ 2 - 1) - 2 * (a i * b i) + 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sub, ha, hb]
      ring
    simpa [-Complex.ofReal_pow] using congrArg Complex.re h
  simp only [he, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul]
  simp only [← Complex.re_sum]
  linarith only [(abs_le.mp ((Complex.abs_re_le_norm _).trans h₁)).1,
    (abs_le.mp ((Complex.abs_re_le_norm _).trans h₂)).1,
    (abs_le.mp ((Complex.abs_re_le_norm _).trans h₃)).2]

variable [DecidableEq K]

private lemma square_support (hq : q % 4 = 1) (d : ℕ)
    (hs : ∀ x : Kˣ, χ x.val = 1 → firstObject ι d x = firstObject ι d x⁻¹)
    (η : MulChar K ℂ) (he : η ^ 4 ≠ 1) :
    mellinSignedSum K hq η = mellinSignedSum K hq (η * χ) ∨
      jacobiPhase K hq η ^ (2 * d) = 1 := by
  let f := firstObject (K := K) ι d
  have hu : mellinTransform f η + mellinTransform f (η * χ) =
      mellinTransform f η⁻¹ + mellinTransform f (η⁻¹ * χ) := by
    unfold mellinTransform
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Fintype.sum_equiv (Equiv.inv _) _ _ fun x ↦ ?_
    rw [Equiv.inv_apply, MulChar.mul_apply, MulChar.mul_apply, Units.val_inv_eq_inv_val,
      MulChar.inv_apply', inv_inv, chi_inv, ← add_mul, ← add_mul]
    rcases quadraticChar_dichotomy x.ne_zero with h | h
    · rw [show f x = f x⁻¹ from hs x (by simp [h])]
    · rw [show χ x.val = -1 by simp [h]]
      ring
  have hc : MulChar.IsQuadratic χ := (quadraticChar_isQuadratic K).comp _
  have ht (μ : MulChar K ℂ) :
      mellinTransform f μ = mellinSignedSum K hq μ * jacobiPhase K hq μ ^ d := by
    rw [show f = trace ι (rawProduct K ι 1 0 d) from rfl, mellinTransform_rawProduct,
      mellinTransform_phasePower ι μ hq, ite_eq_right (by omega : ¬ (d : ℤ) < 0),
      Int.natAbs_natCast, pow_zero, one_mul, pow_one]
    exact congrArg (· * _) (mellinSignedSum_eq_traceFunction ι hq μ).symm
  have hj (μ : MulChar K ℂ) : jacobiPhase K hq μ⁻¹ = jacobiPhase K hq (μ * χ) := by
    rw [jacobiPhase, jacobiPhase, jacobi_inv_twist hq]
  rw [ht, ht, ht, ht, show η⁻¹ * χ = (η * χ)⁻¹ by rw [mul_inv, hc.inv],
    mellinSignedSum_inv, mellinSignedSum_inv, hj, hj, mul_assoc η, ← sq, hc.sq_eq_one,
    mul_one] at hu
  have hm : (mellinSignedSum K hq η - mellinSignedSum K hq (η * χ)) *
      (jacobiPhase K hq η ^ d - jacobiPhase K hq (η * χ) ^ d) = 0 := by
    linear_combination hu
  rcases mul_eq_zero.mp hm with h | h
  · exact .inl (sub_eq_zero.mp h)
  right
  have h' := congrArg (· ^ d) (Mellin.jacobiPhase_mul_twist K hq he)
  rw [mul_pow, ← sub_eq_zero.mp h, one_pow, ← sq, ← pow_mul, mul_comm d] at h'
  exact h'

omit [Fact (ringChar K ≠ 2)] in
private lemma short_sum_bound [Fintype (MulChar K ℂ)] [DecidableEq (MulChar K ℂ)]
    (hq : q % 4 = 1) (d : ℕ) (hlarge : 500000 * (1 + (d : ℝ)) < Real.sqrt q)
    (m n : ℕ) (j : ℤ) (hn : m + n ≤ 2) (hj : |j| ≤ 64 * (d : ℤ))
    (hl : m + n = 2 → j = 0) (hne : m ≠ 0 ∨ n ≠ 0 ∨ j ≠ 0)
    (ha : (Finset.univ.filter (fun η : MulChar K ℂ ↦ η ^ 4 ≠ 1)).Nonempty) :
    let s := Finset.univ.filter (fun η : MulChar K ℂ ↦ η ^ 4 ≠ 1)
    ‖∑ η ∈ s, (U ℂ m).eval (mellinSignedSum K hq η / 2) *
        (U ℂ n).eval (mellinSignedSum K hq (η * χ) / 2) * jacobiPhase K hq η ^ j‖ ≤
      s.card / (64 : ℝ) := by
  intro s
  have h := norm_admissible_marginal_mixed_low hq m n j hne (by omega) ha
  have hp : 0 < (s.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ha
  have hj' : |(j : ℝ)| ≤ 64 * d := by exact_mod_cast hj
  dsimp only at h
  rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hp] at h
  rw [div_eq_mul_one_div]
  refine h.trans (mul_le_mul_of_nonneg_left ?_ hp.le)
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have hm : m ≤ 2 := by omega
  have hn' : n ≤ 2 := by omega
  interval_cases m <;> interval_cases n <;> norm_num <;> linarith

omit [Fact (ringChar K ≠ 2)] in
private lemma phase_energy [Fintype (MulChar K ℂ)] [DecidableEq (MulChar K ℂ)]
    (hq : q % 4 = 1) {d : ℕ} (hd : d ≠ 0)
    (hlarge : 500000 * (1 + (d : ℝ)) < Real.sqrt q)
    (ha : (Finset.univ.filter (fun η : MulChar K ℂ ↦ η ^ 4 ≠ 1)).Nonempty) :
    let s := Finset.univ.filter (fun η : MulChar K ℂ ↦ η ^ 4 ≠ 1)
    ∑ η ∈ s, ‖∑ a : Fin 32, jacobiPhase K hq η ^ (2 * d * a.val)‖ ^ 2 ≤
      48 * (s.card : ℝ) := by
  intro s
  refine energy s (fun a η ↦ jacobiPhase K hq η ^ (2 * d * a.val)) fun a b ↦ ?_
  let j : ℤ := 2 * d * ((a.val : ℤ) - b.val)
  have he (η : MulChar K ℂ) (hη : η ∈ s) :
      jacobiPhase K hq η ^ (2 * d * a.val) * star (jacobiPhase K hq η ^ (2 * d * b.val)) =
        jacobiPhase K hq η ^ j := by
    have hm := Mellin.jacobiPhase_mul_twist K hq (Finset.mem_filter.mp hη).2
    have hc : star (jacobiPhase K hq η) = (jacobiPhase K hq η)⁻¹ := by
      rw [← eq_inv_of_mul_eq_one_right hm, Complex.star_def, jacobiPhase, jacobiPhase,
        map_div₀, jacobi_conj, jacobi_inv_twist hq, Complex.conj_ofReal]
    have hz : jacobiPhase K hq η ≠ 0 := left_ne_zero_of_mul_eq_one hm
    rw [star_pow, hc, show j = (↑(2 * d * a.val : ℕ) : ℤ) - ↑(2 * d * b.val : ℕ) by
      unfold j; push_cast; ring, zpow_sub₀ hz, zpow_natCast, zpow_natCast, inv_pow, div_eq_mul_inv]
  rw [← Complex.re_sum, Finset.sum_congr rfl he]
  by_cases h : b = a
  · subst b
    simpa [j] using (show (0 : ℝ) ≤ s.card / 64 by positivity)
  have hj : j ≠ 0 := mul_ne_zero (by positivity)
    (sub_ne_zero.mpr (by exact_mod_cast (show a.val ≠ b.val from fun e ↦ h (Fin.ext e.symm))))
  have hb : |j| ≤ 64 * (d : ℤ) := by
    unfold j
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (d : ℤ))]
    have hdiff : |(a.val : ℤ) - b.val| ≤ 32 := by rw [abs_le]; omega
    nlinarith
  rw [ite_eq_right h, zero_add]
  refine (Complex.re_le_norm _).trans ?_
  simpa using short_sum_bound hq d hlarge 0 0 j (by decide) hb (by omega) (by omega) ha

/-- In a sufficiently large field, the phase cannot make the first object
inversion-invariant on the squares. -/
theorem firstObject_not_symmetric (hq : q % 4 = 1) {d : ℕ} (hd : d ≠ 0)
    (hlarge : 500000 * (1 + (d : ℝ)) < Real.sqrt q) :
    ¬ ∀ x : Kˣ, χ x.val = 1 → firstObject ι d x = firstObject ι d x⁻¹ := by
  classical
  intro hs
  let := Fintype.ofFinite (MulChar K ℂ)
  let s := Finset.univ.filter (fun η : MulChar K ℂ ↦ η ^ 4 ≠ 1)
  have ha : s.Nonempty := by
    have hcyc : IsCyclic (MulChar K ℂ) :=
      (MulChar.mulEquiv_units K ℂ).some.isCyclic.mpr inferInstance
    have hb : (Finset.univ.filter (fun η : MulChar K ℂ ↦ η ^ 4 = 1)).card ≤ 4 :=
      IsCyclic.card_pow_eq_one_le (by decide)
    have ht : (Finset.univ.filter (fun η : MulChar K ℂ ↦ η ^ 4 = 1)).card +
        s.card = (Finset.univ : Finset (MulChar K ℂ)).card :=
      Finset.card_filter_add_card_filter_not (fun η : MulChar K ℂ ↦ η ^ 4 = 1)
    rw [Finset.card_univ, Fintype.card_congr (MulChar.mulEquiv_units K ℂ).some.toEquiv,
      Fintype.card_units] at ht
    have hq' : 5 < q := by
      have := Real.sqrt_le_self_iff.mpr (Or.inr (show 1 ≤ (q : ℝ) by
        exact_mod_cast Fintype.card_pos (α := K)))
      exact_mod_cast (show (5 : ℝ) < q by linarith)
    apply Finset.card_pos.mp
    omega
  let A := mellinSignedSum K hq
  let B := fun η ↦ A (η * χ)
  have hu : ∑ η ∈ s, ‖A η - B η‖ ^ 2 ≤ 48 * (s.card : ℝ) / 64 := by
    refine le_trans ?_ (div_le_div_of_nonneg_right (phase_energy hq hd hlarge ha)
      (by norm_num : (0 : ℝ) ≤ 64))
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun η hη ↦ ?_
    rcases square_support ι hq d hs η (Finset.mem_filter.mp hη).2 with h | h
    · rw [show A η = B η from h, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)]
      positivity
    have he (a : Fin 32) : jacobiPhase K hq η ^ (2 * d * a.val) = 1 := by
      rw [pow_mul, h, one_pow]
    have hb : ‖A η - B η‖ ≤ 4 := (norm_sub_le _ _).trans (by
      exact (add_le_add (norm_mellinSignedSum_le_two hq η)
        (norm_mellinSignedSum_le_two hq (η * χ))).trans (by norm_num))
    simp_rw [he]
    norm_num
    nlinarith [norm_nonneg (A η - B η)]
  have h (m n : ℕ) (hm : m + n = 2) :=
    (short_sum_bound hq d hlarge m n 0 hm.le (by simp) (by simp) (by omega) ha).trans
      (show (s.card : ℝ) / 64 ≤ s.card / 8 by linarith [Nat.cast_nonneg (α := ℝ) s.card])
  have he (z : ℂ) : (U ℂ 2).eval (z / 2) = z ^ 2 - 1 := by rw [U_two]; simp; ring
  have he' (z : ℂ) : (U ℂ 1).eval (z / 2) = z := by rw [U_one]; simp; ring
  have hl := energy_lower s A B (mellinSignedSum_real_of_quad hq)
    (fun η ↦ mellinSignedSum_real_of_quad hq (η * χ))
    (by simpa [A, he] using h 2 0 rfl)
    (by simpa [B, A, he] using h 0 2 rfl)
    (by simpa [B, A, he', -U_one] using h 1 1 rfl)
  linarith only [hl, hu, show 0 < (s.card : ℝ) by exact_mod_cast Finset.card_pos.mpr ha]

end Detection

section Twists

open CategoryTheory Limits KatzMC

private def translate (P : LisseOnDenseOpen K 2) (a : K) : LisseOnDenseOpen K 2 where
  U := P.U
  j := P.j ≫ (affineLine.translationIso K a).hom
  sheaf := P.sheaf
  lisse := P.lisse

private lemma translate_trace (P : LisseOnDenseOpen K 2) (a : K) (n : ℕ) (x : L n) :
    lineTr (translate P a) n (x + algebraMap K (L n) a) = lineTr P n x := by
  let y := (AffineSpace.fieldPointsEquiv K (L n)).symm x
  let i := (affineLine.translationIso K a).hom
  have h : (AffineSpace.fieldPointsEquiv K (L n)).symm (x + algebraMap K (L n) a) =
      i.mapFieldPoints (L n) y := by
    apply (Equiv.symm_apply_eq _).mpr
    conv_lhs => lhs; rw [← (AffineSpace.fieldPointsEquiv K (L n)).apply_symm_apply x]
    exact (affineLine.pointCoord_comp_translation y.val y.property a).symm
  rw [lineTr, affineLineTraceFunction, h]
  exact restrict_composite (i := i) (f := P.j) rfl P.sheaf n y

open ProEtale
omit [Fintype K]
variable [Finite K]

private lemma twist_rank_aux (P : LisseOnDenseOpen K 2) {w : ℝ}
    (hg : P.sheaf.IsGeometricallyIrreducible) (hw : P.sheaf.IsPunctuallyPureOfWeight ι w)
    {V : Scheme} [V.Over (Spec (.of K))]
    (j : V ⟶ P.U) [IsOpenImmersion j] [QuasiCompact j] [IsDominant j]
    [j.IsOver (Spec (.of K))]
    (f : V ⟶ gmScheme K) [f.IsOver (Spec (.of K))]
    (h : IsPullback f j (gmOpen K).ι P.j) :
    ∃ B : LisseOnDenseOpen K 2, B.sheaf.IsGeometricallyIrreducible ∧
      B.sheaf.IsPunctuallyPureOfWeight ι w ∧
      (∀ z : B.U.finitePoints, ∃ x : P.U.finitePoints,
        Module.finrank E (B.sheaf.stalk z).carrier = Module.finrank E (P.sheaf.stalk x).carrier) ∧
      ∀ n (y : (gmScheme K ↘ Spec (.of K)).fieldPoints (L n)),
        B.directImage.traceFunction n ((gmOpen K).ι.mapFieldPoints _ y) =
          (quadraticKummerSheaf K 2).traceFunction n y *
            P.directImage.traceFunction n ((gmOpen K).ι.mapFieldPoints _ y) := by
  have : LocallyOfFiniteType (V ↘ Spec (.of K)) := by
    rw [← comp_over j (Spec (.of K))]
    infer_instance
  have hs : Smooth (P.U ↘ Spec (.of K)) := SmoothOfRelativeDimension.smooth 1 _
  have : Smooth (P.U ↘ Spec (.of K)).geometricFiberToAlgebraicClosure :=
    inferInstanceAs (Smooth (Limits.pullback.snd (P.U ↘ Spec (.of K))
      (Scheme.specAlgebraicClosure K).hom))
  have := IsRegular.of_smooth (P.U ↘ Spec (.of K)).geometricFiberToAlgebraicClosure
  refine ⟨twistedOpen P j f, ?_, isPunctuallyPureOfWeight_kummerTwist f (hw.upperStar j),
    ?_, pull_twist P j f h⟩
  swap
  · intro z
    exact ⟨_, (finrank_stalk_kummerTwist f ((upperStar j).obj P.sheaf) z).trans
      (finrank_stalk_upperStar j P.sheaf z)⟩
  exact NecklaceMC.isGeometricallyIrreducible_kummerTwist f
    (IsIrreducibleAdicLocalSystem.adicUpperStar
      (Scheme.Hom.geometricFiberMap j (comp_over j (Spec (.of K))))
      (Scheme.Hom.dense_range_geometricFiberMap j j.denseRange) hg)

private lemma twist_rank (P : LisseOnDenseOpen K 2) {w : ℝ}
    (hg : P.sheaf.IsGeometricallyIrreducible) (hw : P.sheaf.IsPunctuallyPureOfWeight ι w) :
    ∃ B : LisseOnDenseOpen K 2, B.sheaf.IsGeometricallyIrreducible ∧
      B.sheaf.IsPunctuallyPureOfWeight ι w ∧
      (∀ z : B.U.finitePoints, ∃ x : P.U.finitePoints,
        Module.finrank E (B.sheaf.stalk z).carrier = Module.finrank E (P.sheaf.stalk x).carrier) ∧
      ∀ n, n ≠ 0 → ∀ [Fintype (L n)] [DecidableEq (L n)] (t : (L n)ˣ),
        B.directImage.affineLineTraceFunction n t.val =
          (quadraticChar (L n) t.val : E) * P.directImage.affineLineTraceFunction n t.val := by
  let f : (puncturedOpen P).toScheme ⟶ gmScheme K := puncturedCoordinate P
  have he : f ≫ (gmOpen K).ι = (puncturedOpen P).ι ≫ P.j := puncturedCoordinate_ι P
  have : f.IsOver (Spec (.of K)) := by
    constructor
    change f ≫ (gmOpen K).ι ≫ _ = _
    rw [← Category.assoc, he, Category.assoc, comp_over]
    rfl
  have hf : IsPullback f (puncturedOpen P).ι (gmOpen K).ι P.j :=
    IsOpenImmersion.isPullback _ _ _ _ he.symm (by simp [puncturedOpen])
  have := isDominant_puncturedOpen P
  obtain ⟨B, hi, hp, hr, e⟩ := twist_rank_aux ι P hg hw (puncturedOpen P).ι f hf
  refine ⟨B, hi, hp, hr, ?_⟩
  intro n hn _ _ t
  let i := (gmOpen K).ι
  let y := gmPoint K n t
  have hy : (AffineSpace.fieldPointsEquiv K (L n)).symm t.val =
      i.mapFieldPoints _ y := by
    apply (Equiv.symm_apply_eq _).mpr
    exact (congrArg Units.val ((gmPointsEquiv K (L n)).apply_symm_apply t)).symm
  rw [affineLineTraceFunction, affineLineTraceFunction, hy,
    ← traceFunction_quadraticKummerSheaf K 2 hn t]
  exact e n y

end Twists

section Shift

variable {P : LisseOnDenseOpen K 2} {w : ℝ}

private lemma complement_twist (hq : q % 4 = 1)
    (hi : P.sheaf.IsGeometricallyIrreducible) (hw : P.sheaf.IsPunctuallyPureOfWeight ι w) :
    ∃ D : LisseOnDenseOpen K 2, D.sheaf.IsGeometricallyIrreducible ∧
      D.sheaf.IsPunctuallyPureOfWeight ι w ∧
      (∀ z : D.U.finitePoints, ∃ x : P.U.finitePoints,
        Module.finrank E (D.sheaf.stalk z).carrier = Module.finrank E (P.sheaf.stalk x).carrier) ∧
      ∀ n, n ≠ 0 → ∀ x : L n, x ≠ 1 → lineTr D n x = sχ (1 - x) * lineTr P n x := by
  obtain ⟨T, ht, hwt, hr, he⟩ := twist_rank ι (translate P (-1)) hi hw
  refine ⟨translate T 1, ht, hwt, hr, fun n hn x hx ↦ ?_⟩
  have h := translate_trace T 1 n (x - 1)
  rw [map_one, sub_add_cancel] at h
  have h' := translate_trace P (-1) n x
  rw [map_neg, map_one, ← sub_eq_add_neg] at h'
  have hm := he n hn (Units.mk0 (x - 1) (sub_ne_zero.mpr hx))
  rw [Units.val_mk0, Basic.quadraticChar_sub_comm (extension_card hq hn) x 1] at hm
  rw [h, ← h']
  exact hm

end Shift

section Transform

variable {ψ : AddChar K E} {g : ℕ → E} {w : ℝ} {P : LisseOnDenseOpen K 2}

private lemma transform_formula (hg : GaussData ψ g)
    {Q R W : LisseOnDenseOpen K 2} (hp : P.IsFourierPartner ψ Q)
    (hw : R.IsFourierPartner ψ⁻¹ W) {n : ℕ} (hn : n ≠ 0)
    (hr : ∀ x : (L n)ˣ, lineTr R n x.val = sχ x.val * lineTr Q n x.val) (z : L n) :
    g n * (∑ t, lineTr P n t * sχ (z - t)) =
      lineTr W n z + lineTr R n 0 := by
  let f := fun t ↦ sχ t * FiniteField.fourierTransform ψ (lineTr P n) t
  have ht (x : (L n)ˣ) : lineTr R n x.val = -f x.val := by
    rw [hr x]
    unfold f lineTr
    rw [KatzMC.affineLineTraceFunction_fourierPartner hp hn, mul_neg]
  have he : FiniteField.fourierTransform ψ⁻¹ (lineTr R n) z =
      lineTr R n 0 - FiniteField.fourierTransform ψ⁻¹ f z := by
    have h0 : f 0 = 0 := by simp [f]
    unfold FiniteField.fourierTransform
    rw [sum_split, sum_split (fun t ↦ f t * ψ⁻¹ (Algebra.trace K (L n) (t * z)))]
    simp only [ht, h0, zero_mul, map_zero, AddChar.map_zero_eq_one, mul_one, zero_add, neg_mul,
      Finset.sum_neg_distrib, sub_eq_add_neg]
  unfold f at he
  rw [fourierTransform_mul_quadraticChar_fourierTransform_galoisExtension Fact.out,
    ← hg.eqn n hn] at he
  rw [show lineTr W n z = _ from KatzMC.affineLineTraceFunction_fourierPartner hw hn z,
    he, neg_sub, sub_add_cancel]

private lemma controlled_total (hψ : ψ ≠ 1) (hi : P.sheaf.IsGeometricallyIrreducible)
    (hw : P.sheaf.IsPunctuallyPureOfWeight ι w)
    (h : ∃ n : ℕ, n ≠ 0 ∧ ¬ ∀ x, lineTr P n x = lineTr P n 0) :
    ∃ a, Controlled q ι (w + 1) a ∧ ∀ n, n ≠ 0 → ∑ x, lineTr P n x = -a n := by
  have hψ' := inv_ne_one.mpr hψ
  have hir := isIrreducibleLisse_of_geometricallyIrreducible hi
  rcases exists_fourierPartner_or_punctual (D := P) hψ' hir with ⟨Q, hp⟩ | ⟨G, hG, ⟨e⟩⟩
  · have hh : Controlled q ι (w + 1) (fun n ↦ lineTr Q n 0) := by
      simpa only [map_zero] using controlled_point ι (pure_fourierPartner hψ' hir hw hp) 0
    refine ⟨_, hh, fun n hn ↦ ?_⟩
    simp only [lineTr, KatzMC.affineLineTraceFunction_fourierPartner hp hn,
      FiniteField.fourierTransform, mul_zero, map_zero, AddChar.map_zero_eq_one, mul_one, neg_neg]
  have hr := (punctual_rank G hG hψ e).trans_le (rank_punctual hψ' hi G hG e)
  have hz : Subsingleton (G.stalk (affineLine.origin K)).carrier := by
    by_contra! hn
    have hs (n : ℕ) (x : L n) (hx : x ≠ 0) : G.affineLineTraceFunction n x = 0 := by
      by_contra ht
      classical
      let p (t : L n) := finitePointOfFieldPoint ((AffineSpace.fieldPointsEquiv K _).symm t)
      let S := Finset.univ.filter fun t : L n ↦ p t ∈ hG.toFinset
      have hc : S.card ≤ 1 := by
        refine (card_above (n := n) hG.toFinset).trans (le_trans ?_ hr)
        refine Finset.sum_le_sum fun t ht ↦ ?_
        have : Nontrivial (G.stalk t).carrier := hG.mem_toFinset.mp ht
        exact Nat.le_mul_of_pos_right _ Module.finrank_pos
      have h₀ : (0 : L n) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hG.mem_toFinset.mpr (by unfold p; rw [zero_point]; exact hn)⟩
      refine hx (Finset.card_le_one.mp hc x (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hG.mem_toFinset.mpr ?_⟩) 0 h₀)
      change Nontrivial (G.stalk (p x)).carrier
      by_contra! h'
      apply ht
      rw [affineLineTraceFunction, traceFunction_eq_trace, LinearMap.trace_eq_zero_of_subsingleton]
    obtain ⟨n, hn', hne⟩ := h
    apply hne
    intro x
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero :
      (Fintype.card (L n) : E) ≠ 0)
    unfold lineTr
    rw [← punctual_inversion G hψ e n hn', ← punctual_inversion G hψ e n hn']
    simp only [FiniteField.fourierTransform]
    apply Finset.sum_congr rfl
    intro t _
    by_cases h : t = 0
    · rw [h, zero_mul, zero_mul]
    rw [hs n t h, zero_mul, zero_mul]
  refine ⟨_, Controlled.zero ι, fun n hn ↦ ?_⟩
  have ht : (WeilSheaf.toComplex.obj G).affineLineTraceFunction n 0 =
      -FiniteField.fourierTransform ψ⁻¹ (P.middleExtension.affineLineTraceFunction n) 0 :=
    (WeilComplex.traceFunction_congr e.symm n _).trans
      (WeilComplex.traceFunction_fourierTransform ψ⁻¹ P.middleExtension hn 0)
  rw [KatzMC.affineLineTraceFunction_middleExtension, FiniteField.fourierTransform_neg,
    neg_neg] at ht
  have he := (WeilComplex.traceFunction_toComplex G n _).symm.trans ht
  change G.affineLineTraceFunction n 0 = _ at he
  rw [origin_trace, Subsingleton.elim ((G.stalk (affineLine.origin K)).frobeniusEnd ^ n) 0,
    map_zero] at he
  simpa only [lineTr, FiniteField.fourierTransform, mul_zero, map_zero,
    AddChar.map_zero_eq_one, mul_one, neg_zero] using he.symm

private lemma inverse_twist {Q R : LisseOnDenseOpen K 2} (hψ : ψ ≠ 1)
    (hw : P.sheaf.IsPunctuallyPureOfWeight ι w)
    {z : P.U.finitePoints} (hz : 2 ≤ Module.finrank E (P.sheaf.stalk z).carrier)
    (hp : P.IsFourierPartner ψ Q) (hq : Q.sheaf.IsPunctuallyPureOfWeight ι (w + 1))
    (hi : R.sheaf.IsGeometricallyIrreducible)
    (hr : R.sheaf.IsPunctuallyPureOfWeight ι (w + 1))
    (he : ∀ n, n ≠ 0 → ∀ x : (L n)ˣ, lineTr R n x.val = sχ x.val * lineTr Q n x.val) :
    ∃ W, R.IsFourierPartner ψ⁻¹ W := by
  have hψ' := inv_ne_one.mpr hψ
  rcases exists_fourierPartner_or_punctual (D := R) hψ'
    (isIrreducibleLisse_of_geometricallyIrreducible hi) with H | ⟨G, hG, ⟨e⟩⟩
  · exact H
  have hl := rank_punctual hψ' hi G hG e
  let C := Module.finrank E (Q.directImage.stalk (affineLine.origin K)).carrier
  suffices h : Module.finrank E (P.sheaf.stalk z).carrier ≤ 1 by omega
  refine rank_le_one_of_bound hw C ?_ z
  intro n hn t
  obtain ⟨a, ha⟩ := trace_punctual_inverse G hG hψ e hl hn
  let f := fun x : L n ↦ sχ x * (lineTr R n 0 * ψ.compTrace (L n) (a * x))
  have ht (x : (L n)ˣ) : f x.val = lineTr Q n x.val := by
    unfold f
    rw [← show lineTr R n x.val = _ from ha x.val, he n hn, ← mul_assoc, ← sq,
      ← Int.cast_pow, quadraticChar_sq_one x.ne_zero, Int.cast_one, one_mul]
  have hf : FiniteField.fourierTransform ψ⁻¹ (lineTr Q n) t =
      FiniteField.fourierTransform ψ⁻¹ f t + lineTr Q n 0 := by
    have h0 : f 0 = 0 := by simp [f]
    unfold FiniteField.fourierTransform
    rw [sum_split, sum_split (fun x ↦ f x * ψ⁻¹ (Algebra.trace K (L n) (x * t)))]
    simp only [ht, h0, zero_mul, map_zero, AddChar.map_zero_eq_one, mul_one, zero_add, add_comm]
  let B := ((Nat.card K : ℝ) ^ ((w + 1) / 2)) ^ n
  have hb (T : LisseOnDenseOpen K 2) (hT : T.sheaf.IsPunctuallyPureOfWeight ι (w + 1)) :
      ‖ι (lineTr T n 0)‖ ≤
        Module.finrank E (T.directImage.stalk (affineLine.origin K)).carrier * B := by
    have h := norm_map_traceFunction_le
      (T.hasWeightsAtMost_directImage hT.hasWeightsAtMost) n
      ((AffineSpace.fieldPointsEquiv K (L n)).symm 0)
    rw [zero_point] at h
    exact h
  have hc : ‖ι (lineTr R n 0)‖ ≤ B :=
    (hb R hr).trans (mul_le_of_le_one_left (by unfold B; positivity) (by exact_mod_cast hl))
  have hft : lineTr Q n = fun y ↦ -FiniteField.fourierTransform ψ (lineTr P n) y :=
    funext (KatzMC.affineLineTraceFunction_fourierPartner hp hn)
  have h := gauss_bound ι hψ a t (lineTr R n 0)
  change ‖ι (FiniteField.fourierTransform ψ⁻¹ f t)‖ ≤ _ at h
  have hh := (norm_add_le _ _).trans (add_le_add (h.trans (mul_le_mul_of_nonneg_left
    hc (Real.sqrt_nonneg _))) (hb Q hq))
  rw [← map_add, ← hf, hft, FiniteField.fourierTransform_neg] at hh
  dsimp only at hh
  rw [fourierTransform_inv_fourierTransform hψ, map_neg, norm_neg, map_mul, map_natCast, norm_mul,
    Complex.norm_natCast, ← Nat.card_eq_fintype_card, nat_card_galoisExtension K n hn,
    Nat.cast_pow, ← add_mul] at hh
  exact hh

end Transform

section FiniteSums

open LegendreSecondMoment

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

private def quadMask (x : F) : E := sχ x * sχ (1 - x)

private def applySign (f : F → E) (y : F) : E := ∑ x, f x * sχ (y - x)

private lemma mask_total (hq : Fintype.card F % 4 = 1) :
    ∑ x : F, quadMask x = -1 := by
  have h := sign_conv hq 1
  rw [sum_split]
  simpa only [quadMask, quadraticChar_zero, Int.cast_zero, zero_mul, zero_add, Units.val_one]
    using h

private lemma applySign_mask (x : F) :
    applySign quadMask x = (LegendreIrred.cubic x : E) := by
  rw [applySign, LegendreIrred.cubic, Int.cast_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [show y * (y - 1) * (y - x) = y * (1 - y) * (x - y) by ring,
    map_mul, map_mul, Int.cast_mul, Int.cast_mul, quadMask]

private lemma applySign_twice (hq : Fintype.card F % 4 = 1) (f : F → E) (x : F) :
    applySign (applySign f) x = Fintype.card F * f x - ∑ y, f y := by
  have ht (z : F) : ∑ y, sχ (y - z) * sχ (x - y) =
      (if z = x then (Fintype.card F : E) else 0) - 1 := by
    have h := congrArg (Int.cast : ℤ → E)
      (sum_quadraticChar_mul_sub_eq (Basic.ringChar_ne_two_of_card_mod_four hq) z x)
    rw [Int.cast_sum] at h
    simp only [Basic.quadraticChar_sub_comm hq _ z]
    split_ifs at h ⊢ <;> simpa only [map_mul, Int.cast_mul, Int.cast_sub, Int.cast_natCast,
      Int.cast_one, Int.cast_neg, zero_sub] using h
  simp only [applySign, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc, ← Finset.mul_sum, ht, mul_sub, mul_one, mul_ite, mul_zero,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_comm (f x)]

omit [DecidableEq F] in
private lemma add_endpoints (f g : F → E)
    (h : ∀ x, x ≠ 0 → x ≠ 1 → f x = g x) :
    ∑ x, f x = ∑ x, g x + (f 0 - g 0) + (f 1 - g 1) := by
  classical
  rw [sum_split, sum_split g, ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Fˣ)),
    ← Finset.add_sum_erase _ (fun x : Fˣ ↦ g x.val) (Finset.mem_univ 1)]
  rw [Finset.sum_congr rfl (show ∀ x ∈ Finset.univ.erase (1 : Fˣ), f x.val = g x.val from
    fun x hx ↦ h _ x.ne_zero (fun e ↦ (Finset.mem_erase.mp hx).1 (Units.ext e)))]
  simp only [Units.val_one]
  ring

private lemma sign_zero_sum (hq : Fintype.card F % 4 = 1) (x : F) :
    ∑ y, sχ (x - y) = 0 := by
  rw [← Int.cast_sum, show ∑ y, quadraticChar F (x - y) = ∑ y, quadraticChar F y from
    Equiv.sum_comp (Equiv.subLeft x) (quadraticChar F),
    quadraticChar_sum_zero (Basic.ringChar_ne_two_of_card_mod_four hq), Int.cast_zero]

private lemma recover (hq : Fintype.card F % 4 = 1) (f : F → E) (g r u : E)
    (h : ∀ y, y ≠ 0 → y ≠ 1 → g * applySign f y = u * quadMask y + r) (x : F) :
    g * ((Fintype.card F : E) * f x - ∑ t, f t) =
      u * (LegendreIrred.cubic x : E) +
      (g * applySign f 0 - r) * sχ x + (g * applySign f 1 - r) * sχ (x - 1) := by
  rw [← applySign_twice hq, applySign, Finset.mul_sum,
    add_endpoints _ (fun y ↦ (u * quadMask y + r) * sχ (x - y))
      (fun y hy hy' ↦ by rw [← mul_assoc, h y hy hy'])]
  have hm (y : F) : (u * quadMask y + r) * sχ (x - y) =
      u * (quadMask y * sχ (x - y)) + r * sχ (x - y) := by ring
  have h0 : quadMask (0 : F) = 0 := by simp [quadMask]
  have h1 : quadMask (1 : F) = 0 := by simp [quadMask]
  simp only [hm, Finset.sum_add_distrib, ← Finset.mul_sum, sign_zero_sum hq,
    ← applySign_mask, h0, h1, sub_zero]
  unfold applySign
  ring

private lemma symmetric_on_squares (hq : Fintype.card F % 4 = 1)
    (f : F → E) (g r u : E) (hg : g ≠ 0)
    (h : ∀ y, y ≠ 0 → y ≠ 1 → g * applySign f y = u * quadMask y + r)
    (x : Fˣ) (hx : quadraticChar F x.val = 1) : f x.val = f (x⁻¹).val := by
  let μ := (quadraticChar F).ringHomComp (Int.castRingHom ℂ)
  have hc : (LegendreIrred.cubic (x⁻¹).val : E) = (LegendreIrred.cubic x.val : E) := by
    have he := cubic_inv x
    rw [show μ x.val = 1 by simp [μ, hx], one_mul] at he
    simp only [cubic, MulChar.ringHomComp_apply, eq_intCast] at he
    have he' : LegendreIrred.cubic (x⁻¹).val = LegendreIrred.cubic x.val := by
      unfold LegendreIrred.cubic
      exact_mod_cast he
    rw [he']
  have hi : quadraticChar F (x⁻¹).val = 1 := by
    rw [Units.val_inv_eq_inv_val, ← MulChar.inv_apply', (quadraticChar_isQuadratic F).inv, hx]
  have hv : quadraticChar F ((x⁻¹).val - 1) = quadraticChar F (x.val - 1) := by
    rw [show (x⁻¹).val - 1 = (1 - x.val) * (x⁻¹).val by
      rw [sub_mul, one_mul, Units.mul_inv], map_mul, hi, mul_one,
      Basic.quadraticChar_sub_comm hq]
  have e := recover hq f g r u h (x⁻¹).val
  rw [hc, hv, hi, ← hx, ← recover hq f g r u h] at e
  exact (mul_left_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero : (Fintype.card F : E) ≠ 0)
    (sub_left_injective (mul_left_cancel₀ hg e))).symm

end FiniteSums

section Pairing

open LegendreSecondMoment

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

private lemma signed_total (hq : Fintype.card F % 4 = 1) :
    ∑ x : Fˣ, signed x.val = -2 := by
  obtain ⟨e⟩ := PadicAlgCl.nonempty_ringHom_complex 2
  apply e.injective
  have h := mellinSignedSum_one_eq hq
  rw [signed_full] at h
  have he : ∑ x : F, ∑ t : F, (1 : MulChar F ℂ) x *
      (MulChar.ringHomComp (quadraticChar F) (Int.castRingHom ℂ))
        ((1 - x) * (t * (t - 1) * (t - x))) = -∑ x : Fˣ, e (signed x.val) := by
    rw [sum_split_complex]
    simp only [MulChar.map_zero, zero_mul, Finset.sum_const_zero, zero_add,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [MulChar.one_apply x.isUnit, one_mul, signed, LegendreIrred.cubic,
      MulChar.ringHomComp_apply, map_mul, eq_intCast, Int.cast_mul, Int.cast_sum, map_sum,
      map_intCast, map_neg, mul_neg, neg_neg, Finset.mul_sum]
  rw [he, div_eq_inv_mul] at h
  rw [map_sum, map_neg, map_ofNat]
  exact neg_eq_iff_eq_neg.mp (mul_left_cancel₀ (by positivity) h)
where
  sum_split_complex (f : F → ℂ) : ∑ t, f t = f 0 + ∑ x : Fˣ, f x.val := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0)]
    congr 1
    rw [Finset.sum_subtype _ (p := fun z : F ↦ z ≠ 0) (by simp)]
    exact (Equiv.sum_comp (unitsEquivNeZero : Fˣ ≃ {z : F // z ≠ 0}) fun z ↦ f z.val).symm

private lemma cubic_endpoints (hq : Fintype.card F % 4 = 1) :
    LegendreIrred.cubic (0 : F) = -1 ∧ LegendreIrred.cubic (1 : F) = -1 := by
  have hp := Basic.ringChar_ne_two_of_card_mod_four hq
  constructor
  · rw [LegendreIrred.cubic, ← Basic.quadraticChar_neg_one_of_card_mod_four hq,
      ← sum_quadraticChar_t_sq_mul_t_sub_one hp]
    exact Finset.sum_congr rfl fun t _ ↦ congrArg _ (by ring)
  rw [LegendreIrred.cubic, ← sum_quadraticChar_t_mul_t_sub_one_sq hp]
  exact Finset.sum_congr rfl fun t _ ↦ congrArg _ (by ring)

private def rawPair (c d : ℕ) (g : E) (F : Type) [Field F] [Fintype F] [DecidableEq F] : E :=
  ∑ x : Fˣ, signed x.val * (sχ x.val ^ c * (g ^ d * iterateSigned d x.val))

private lemma rawPair_input (hq : Fintype.card F % 4 = 1) (c d : ℕ) (g a b v : E)
    (D : F → E) (hv : ∑ x : Fˣ, sχ x.val * signed x.val = -v)
    (he : ∀ x : Fˣ, x.val ≠ 1 → D x.val = sχ (1 - x.val) *
      (sχ x.val ^ c * (g ^ d * iterateSigned d x.val) - a - b * sχ x.val)) :
    ∑ x, D x * (LegendreIrred.cubic x : E) =
      -rawPair c d g F - (D 0 + D 1 + (a + a) + b * v) := by
  let f (x : Fˣ) := signed x.val * (sχ x.val ^ c * (g ^ d * iterateSigned d x.val))
  have h (x : Fˣ) : D x.val * (LegendreIrred.cubic x.val : E) =
      -f x + a * signed x.val + b * (sχ x.val * signed x.val) -
        (if x = 1 then D 1 else 0) := by
    by_cases hx : x = 1
    · simp [hx, f, signed, (cubic_endpoints hq).2]
    rw [ite_eq_right hx, he x (fun e ↦ hx (Units.ext e))]
    unfold f signed
    ring
  rw [sum_split, (cubic_endpoints hq).1]
  simp only [h, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_neg_distrib, signed_total hq, hv, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Int.cast_neg, Int.cast_one]
  change _ = -(∑ x, f x) - _
  ring

private lemma rawPair_output (hq : Fintype.card F % 4 = 1) (D W Z : F → E) (g r : E)
    (hw : ∀ y, g * applySign D y = W y + r)
    (hz : ∀ y, y ≠ 0 → y ≠ 1 → Z y = quadMask y * W y) :
    g * (∑ x, D x * (LegendreIrred.cubic x : E)) = (∑ y, Z y) - Z 0 - Z 1 - r := by
  have he : ∑ y, Z y = ∑ y, quadMask y * W y + Z 0 + Z 1 := by
    simpa [quadMask] using add_endpoints Z (fun y ↦ quadMask y * W y) hz
  have hs : ∑ y, quadMask y * (g * applySign D y) = ∑ y, quadMask y * W y - r := by
    simp only [hw, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, mask_total hq]
    ring
  rw [he, sub_right_comm _ (Z 0), add_sub_cancel_right, add_sub_cancel_right, ← hs]
  simp only [← applySign_mask, applySign, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Basic.quadraticChar_sub_comm hq y x]
  ring

end Pairing

section SignedInput

variable {ψ : AddChar K E} {g : ℕ → E}

private lemma first_extension (hq : q % 4 = 1) {n : ℕ} [Fact (ringChar (L n) ≠ 2)]
    (hn : n ≠ 0) (d : ℕ) (x : (L n)ˣ) :
    ι (((-((halfTwist K 2 ι : E) ^ 2) * (halfTwist K 2 ι : E) ^ d) ^ n) *
      iterateSigned d x.val) = (-1) ^ (n + 1) * firstObject ι d x := by
  have hp (y : (L n)ˣ) := (ext_phase ι hn d y).trans (one_mul _).symm
  have h := ext_convolution ι hn _ _ _ _ (ext_legendre ι hn) hp x
  rw [mul_one] at h
  rw [← trace_raw_signed ι hq hn d x]
  exact h

include ι in
private lemma not_constant (hq : q % 4 = 1) (hg : GaussData ψ g)
    {d : ℕ} (hd : d ≠ 0) (c : ℕ) (D W Z : LisseOnDenseOpen K 2)
    (a b r : ℕ → E)
    (he : ∀ n, n ≠ 0 → ∀ x : (L n)ˣ, x.val ≠ 1 → lineTr D n x.val = sχ (1 - x.val) *
      (sχ x.val ^ c * (g n ^ d * iterateSigned d x.val) - a n - b n * sχ x.val))
    (hw : ∀ n, n ≠ 0 → ∀ y, g n * applySign (lineTr D n) y = lineTr W n y + r n)
    (hz : ∀ n, n ≠ 0 → ∀ y, y ≠ 0 → y ≠ 1 → lineTr Z n y = quadMask y * lineTr W n y) :
    ∃ n : ℕ, n ≠ 0 ∧ ¬ ∀ x, lineTr Z n x = lineTr Z n 0 := by
  obtain ⟨n, hn, hq'⟩ := large_field K (500000 * (1 + (d : ℝ))) (by
    linarith [Nat.cast_nonneg (α := ℝ) d])
  have hF := extension_card hq hn
  have : Fact (ringChar (L n) ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hF⟩
  rw [Nat.card_eq_fintype_card, ← Nat.cast_pow, ← ext_card hn] at hq'
  refine ⟨n, hn, fun h ↦ firstObject_not_symmetric ι hF hd hq' fun x hx ↦ ?_⟩
  have hm (y : L n) (hy : y ≠ 0) (hy' : y ≠ 1) :
      g n * applySign (lineTr D n) y = lineTr Z n 0 * quadMask y + r n := by
    have hs : quadMask y ^ 2 = 1 := by
      rw [quadMask, mul_pow, ← Int.cast_pow, ← Int.cast_pow, quadraticChar_sq_one hy,
        quadraticChar_sq_one (sub_ne_zero.mpr (Ne.symm hy')), Int.cast_one, one_mul]
    rw [hw n hn, ← h y, hz n hn y hy hy', mul_right_comm, ← sq, hs, one_mul]
  have hχ : quadraticChar (L n) x.val = 1 := by
    rcases quadraticChar_dichotomy x.ne_zero with h | h
    · exact h
    norm_num [h] at hx
  by_cases hx1 : x.val = 1
  · rw [show x = 1 from Units.ext hx1, inv_one]
  have hx' : (x⁻¹).val ≠ 1 := by
    intro e
    exact hx1 (congrArg Units.val (inv_eq_one.mp (show x⁻¹ = 1 from Units.ext e)))
  have hi : quadraticChar (L n) (x⁻¹).val = 1 := by
    rw [Units.val_inv_eq_inv_val, ← MulChar.inv_apply', (quadraticChar_isQuadratic _).inv, hχ]
  have hc : quadraticChar (L n) (1 - (x⁻¹).val) = quadraticChar (L n) (1 - x.val) := by
    rw [show 1 - (x⁻¹).val = (x.val - 1) * (x⁻¹).val by
      rw [sub_mul, one_mul, Units.mul_inv], map_mul, hi, mul_one,
      Basic.quadraticChar_sub_comm hF]
  have ht := symmetric_on_squares hF _ _ _ _ (by simpa using hg.ne hq hn 1) hm x hχ
  rw [he n hn x hx1, he n hn x⁻¹ hx', hi, hχ, hc, Int.cast_one, one_pow, one_mul, one_mul] at ht
  have hu : sχ (1 - x.val) ≠ 0 := by
    exact Int.cast_ne_zero.mpr (mt quadraticChar_eq_zero_iff.mp
      (sub_ne_zero.mpr (Ne.symm hx1)))
  have hi' := mul_left_cancel₀ (hg.ne hq hn d) (sub_left_injective
    (sub_left_injective (mul_left_cancel₀ hu ht)))
  apply mul_left_cancel₀ (pow_ne_zero (n + 1) (neg_ne_zero.mpr (one_ne_zero : (1 : ℂ) ≠ 0)))
  rw [← first_extension ι hq hn, ← first_extension ι hq hn, hi']

private lemma signed_input (hq : q % 4 = 1) (hg : GaussData ψ g)
    (d c : ℕ) (hc : c ≤ 1) :
    ∃ (P : LisseOnDenseOpen K 2) (a b : ℕ → E), P.sheaf.IsGeometricallyIrreducible ∧
      P.sheaf.IsPunctuallyPureOfWeight ι (1 + 2 * d) ∧
      Controlled q ι (2 * d) a ∧ Controlled q ι (2 * d) b ∧
      ∀ n, n ≠ 0 → ∀ x : (L n)ˣ, lineTr P n x.val =
        sχ x.val ^ c * (g n ^ d * iterateSigned d x.val) - a n - b n * sχ x.val := by
  obtain ⟨P, a, b, hp, hw, ha, hb, ht⟩ := decompose_signed ι hq hg d
  interval_cases c
  · refine ⟨P, a, b, hp, hw, ha, hb, fun n hn x ↦ ?_⟩
    rw [ht n hn, pow_zero, one_mul]
    ring
  obtain ⟨B, hi, hB, he⟩ := exists_twist_nonzero ι P hp hw
  refine ⟨B, b, a, hi, hB, hb, ha, fun n hn x ↦ ?_⟩
  have he' : lineTr B n x.val = sχ x.val * lineTr P n x.val := he n hn x
  rw [he', ht n hn, pow_one]
  have h : sχ x.val ^ 2 = 1 := by rw [← Int.cast_pow, quadraticChar_sq_one x.ne_zero]; simp
  linear_combination -b n * h

end SignedInput

section Weights

variable {a b : ℕ → E} {w : ℝ} {ψ : AddChar K E} {g : ℕ → E}

omit [Fact (ringChar K ≠ 2)] in
private lemma controlled_roots (ha : Controlled q ι w a) (S : Multiset E)
    (h : ∀ x ∈ S, x ≠ 0 ∧ ‖ι x‖ = q) :
    Controlled q ι (w + 2) (fun n ↦ a n * LegendreIrred.powers S n) := by
  induction S using Multiset.induction_on with
  | empty => simpa [LegendreIrred.powers] using
      (Controlled.zero ι : Controlled q ι (w + 2) (fun _ ↦ 0))
  | @cons x S ih =>
    obtain ⟨hx, hm⟩ := h x (Multiset.mem_cons_self _ _)
    have hg : Controlled q ι (w + 2) (fun n ↦ x ^ n * a n) := by
      obtain ⟨A, hw, e⟩ := ha
      refine ⟨A.rescale x, rescale_weight ι hw hx ?_, fun n ↦ ?_⟩
      · rw [hm, add_div, Real.rpow_add (by positivity : 0 < (q : ℝ)), div_self (by norm_num),
          Real.rpow_one, mul_comm]
      dsimp only
      rw [FrobeniusModule.trace_frobeniusEnd_rescale_pow _ hx, e]
    have h' := hg.add ι (ih (fun y hy ↦ h y (Multiset.mem_cons_of_mem hy)))
    simp only [LegendreIrred.powers, Multiset.map_cons, Multiset.sum_cons, mul_add]
    simpa only [LegendreIrred.powers, mul_comm (x ^ _) (a _)] using h'

private lemma controlled_fibre (hb : Controlled q ι w b) :
    Controlled q ι (w + 2) (fun n ↦ b n *
      LinearMap.trace E _ ((fibre K).frobeniusEnd ^ (2 * n))) := by
  simp_rw [← LegendreIrred.powers_squares]
  apply controlled_roots ι hb
  have hp := isPunctuallyPureOfWeight_legendreSheaf K 2 ι (LegendreIrred.minusOne K)
  rw [Scheme.Hom.residueCard, LegendreIrred.minusOne, degree_parameterPoint, pow_one,
    Nat.card_eq_fintype_card] at hp
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
  have he := (Module.End.hasEigenvalue_iff_isRoot_charpoly (fibre K).frobeniusEnd y).mpr
    (Polynomial.isRoot_of_mem_roots hy)
  refine ⟨pow_ne_zero _ (FrobeniusModule.ne_zero_of_hasEigenvalue he), ?_⟩
  rw [map_pow, norm_pow, hp y he, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]

private lemma controlled_pair (hq : q % 4 = 1) (hg : GaussData ψ g)
    {d : ℕ} (hd : d ≠ 0) (c : ℕ) (hc : c ≤ 1) :
    ∃ t, Controlled q ι (1 + 2 * d + 2 + 1) t ∧
      ∀ n, n ≠ 0 → g n * rawPair c d (g n) (L n) = t n := by
  obtain ⟨P, a, b, hi, hw, ha, hb, he⟩ := signed_input ι hq hg d c hc
  have hs := rank_gap hq hg P.directImage 1 (ha.series ι) (hb.series ι) (d := d) (by
    intro n hn x hx
    simpa only [hx, mul_one, one_mul, one_pow, lineTr] using he n hn x)
  rw [one_mul, one_mul, point_rank, point_rank] at hs
  have hr : lineRank P (-1) = lineRank P 1 + 2 := by unfold lineRank; exact_mod_cast hs
  obtain ⟨D, hiD, hwD, hD, eD⟩ := complement_twist ι hq hi hw
  obtain ⟨z, -⟩ := D.sheaf.exists_nontrivial_stalk_of_not_isZero
    (isIrreducibleLisse_of_geometricallyIrreducible hiD).2.1
  obtain ⟨x, hx⟩ := hD z
  have h2 : 2 ≤ Module.finrank E (D.sheaf.stalk z).carrier :=
    (show 2 ≤ lineRank P (-1) by omega).trans
      ((finrank_stalk_directImage_le P x _).trans_eq hx.symm)
  obtain ⟨Q, hp, hiQ, hwQ, -⟩ := exists_middleConvolution_of_isFourierNonexceptional
    hg.nontrivial (D := D) hiD
    (isFourierNonexceptional_of_geometricallyIrreducible_of_two_le_finrank
      (D := D) hiD h2 ψ) hwD
  obtain ⟨R, hiR, hwR, eR⟩ := exists_twist_nonzero ι Q hiQ hwQ
  obtain ⟨W, hW⟩ := inverse_twist ι hg.nontrivial hwD h2 hp hwQ hiR hwR (fun n hn ↦ eR n hn)
  have hiW := isGeometricallyIrreducible_fourierPartner (inv_ne_one.mpr hg.nontrivial) hiR hW
  have hwW := pure_fourierPartner (inv_ne_one.mpr hg.nontrivial)
    (isIrreducibleLisse_of_geometricallyIrreducible hiR) hwR hW
  rw [add_assoc (1 + 2 * (d : ℝ)) 1 1, one_add_one_eq_two] at hwW
  obtain ⟨Y, hiY, hwY, eY⟩ := exists_twist_nonzero ι W hiW hwW
  obtain ⟨Z, hiZ, hwZ, -, eZ⟩ := complement_twist ι hq hiY hwY
  have he' (n : ℕ) (hn : n ≠ 0) (x : (L n)ˣ) (hx : x.val ≠ 1) :
      lineTr D n x.val = sχ (1 - x.val) *
        (sχ x.val ^ c * (g n ^ d * iterateSigned d x.val) - a n - b n * sχ x.val) := by
    rw [eD n hn _ hx, he n hn]
  have hw' (n : ℕ) (hn : n ≠ 0) (y : L n) :
      g n * applySign (lineTr D n) y = lineTr W n y + lineTr R n 0 :=
    transform_formula hg hp hW hn (eR n hn) y
  have hz' (n : ℕ) (hn : n ≠ 0) (y : L n) (hy : y ≠ 0) (hy' : y ≠ 1) :
      lineTr Z n y = quadMask y * lineTr W n y := by
    have h : lineTr Y n y = sχ y * lineTr W n y := eY n hn (Units.mk0 y hy)
    rw [eZ n hn y hy', h, quadMask]
    ring
  obtain ⟨t, ht, et⟩ := controlled_total ι hg.nontrivial hiZ hwZ
    (not_constant ι hq hg hd c D W Z a b _ he' hw' hz')
  have hD' := ((controlled_point ι hwD 0).add ι (controlled_point ι hwD 1)).raise ι
  have ha' := ((ha.add ι ha).raise ι).raise ι
  have hb' := controlled_fibre ι hb
  rw [add_comm 1 (2 * (d : ℝ)), add_assoc, one_add_one_eq_two] at hD'
  rw [add_assoc (2 * (d : ℝ)), one_add_one_eq_two] at ha'
  have hu := (((hD'.add ι ha').add ι hb').gauss ι hq hg).raise ι
  rw [show 2 * (d : ℝ) + 2 + 1 + 1 = 1 + 2 * d + 2 + 1 by ring] at hu
  have hr' := ((controlled_point ι hwR 0).raise ι).raise ι
  rw [add_assoc (1 + 2 * (d : ℝ)) 1 1, one_add_one_eq_two] at hr'
  have hz := ((controlled_point ι hwZ 0).add ι (controlled_point ι hwZ 1)).raise ι
  refine ⟨_, ((ht.add ι hz).add ι hr').add ι hu, fun n hn ↦ ?_⟩
  have h := rawPair_output (extension_card hq hn) _ _ _ _ _ (hw' n hn) (hz' n hn)
  rw [et n hn, rawPair_input (extension_card hq hn) c d (g n) _ _ _ _
    (fibre_traces hq hn).2 (he' n hn)] at h
  simp only [map_zero, map_one]
  linear_combination -h

end Weights

section Normalization

local notation "α₀" => (halfTwist K 2 ι : E)
local notation "M" m:max n:max d:max => marginalTerms K ι m n (d : ℤ)

/-- Power traces for the two raw quadratic products.
For the square, adding the phase restores the term removed by the Chebyshev recurrence. -/
def pairSequence (K : Type) [Field K] [Fintype K] [Fact (ringChar K ≠ 2)]
    (ι : E →+* ℂ) (c d i : ℕ) : E :=
  if c = 0 then combinationPowerTrace (marginalTerms K ι 2 0 d) i +
    combinationPowerTrace (marginalTerms K ι 0 0 d) i
  else combinationPowerTrace (marginalTerms K ι 1 1 d) i

private lemma pair_series (c d : ℕ) : Series ⊤ (pairSequence K ι c d) ∧
    pairSequence K ι c d 0 = (-1 : E) ^ (d + 1) * (4 * (1 + d)) := by
  have hz (m n : ℕ) := (combination_series (M m n d)).2.trans
    (congrArg (Int.cast : ℤ → E) (combinationEuler_marginalTerms ι m n d))
  constructor
  · unfold pairSequence
    by_cases hc : c = 0
    · simpa only [pairSequence, hc, ite_true] using
        (combination_series (M 2 0 d)).1.add (combination_series (M 0 0 d)).1
    simpa only [pairSequence, ite_eq_right hc] using (combination_series (M 1 1 d)).1
  unfold pairSequence
  split <;> simp only [hz, Int.natAbs_natCast, rankBound] <;>
    norm_num [Nat.choose, pow_add] <;> ring

private lemma map_pair_one [DecidableEq K] (hq : q % 4 = 1) (c d : ℕ) (hc : c ≤ 1) :
    ι (pairSequence K ι c d 1) = bandPairing K ι c d := by
  interval_cases c
  · rw [pairSequence, ite_eq_left rfl, map_add, map_combinationPowerTrace,
      map_combinationPowerTrace, sumTrace_marginalTerms_two_eq_bandPairing ι hq]
    simp [sumTrace, marginalTerms, chebyshev]
  rw [pairSequence, ite_eq_right (by decide : (1 : ℕ) ≠ 0), map_combinationPowerTrace,
    sumTrace_marginalTerms_cross_eq_bandPairing ι hq]

private lemma map_pair_extension (hq : q % 4 = 1) (c d : ℕ) (hc : c ≤ 1)
    {i : ℕ} [Fact (ringChar (L i) ≠ 2)] (hi : i ≠ 0) :
    ι (pairSequence K ι c d i) = bandPairing (L i) ι c d := by
  have hs : ((-1 : ℂ) ^ (i + 1)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  have h := extension_card hq hi
  interval_cases c
  · rw [pairSequence, ite_eq_left rfl, map_add, combinationPowerTrace_extension ι hi,
      combinationPowerTrace_extension ι hi, Nat.add_zero, hs, Nat.add_zero, pow_zero,
      one_mul, one_mul, sumTrace_marginalTerms_two_eq_bandPairing ι h]
    simp [sumTrace, marginalTerms, chebyshev]
  rw [pairSequence, ite_eq_right (by decide : (1 : ℕ) ≠ 0), combinationPowerTrace_extension ι hi,
    show (1 : ℕ) + 1 = 2 from rfl, hs, one_mul, sumTrace_marginalTerms_cross_eq_bandPairing ι h]

private lemma pair_raw (hq : q % 4 = 1) (c d : ℕ) (hc : c ≤ 1) {i : ℕ} (hi : i ≠ 0)
    (g : E) :
    (α₀ ^ (4 + d)) ^ i * rawPair c d g (L i) = g ^ d * pairSequence K ι c d i := by
  have : Fact (ringChar (L i) ≠ 2) :=
    ⟨Basic.ringChar_ne_two_of_card_mod_four (extension_card hq hi)⟩
  apply ι.injective
  rw [map_mul, map_mul, map_pair_extension ι hq c d hc hi, rawPair, map_sum, bandPairing,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have ht := ext_legendre ι hi x
  rw [extFn, trace_signed_extension ι hi] at ht
  have hf := first_extension ι hq hi d x
  have hm := congrArg₂ (· * ·) ht hf
  have hs : ((-1 : ℂ) ^ (i + 1)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  rw [← map_mul, mul_mul_mul_comm, ← mul_pow,
    show -(α₀ ^ 2) * (-(α₀ ^ 2) * α₀ ^ d) = α₀ ^ (4 + d) by ring,
    mul_mul_mul_comm ((-1 : ℂ) ^ _), ← sq, hs, one_mul] at hm
  rw [mul_assoc (_ ^ _ : ℂ) _ (firstObject ι d x), ← hm]
  simp only [map_mul, map_intCast, MulChar.ringHomComp_apply, eq_intCast, map_pow]
  ring

variable {ψ : AddChar K E} {g : ℕ → E}

omit [Fact (ringChar K ≠ 2)] in
private lemma scaled_weight (hq : q % 4 = 1) (hg : GaussData ψ g) (d : ℕ) :
    ‖ι (α₀ ^ (4 + d) / (-g 1) ^ (d + 1))‖ *
      (q : ℝ) ^ ((1 + 2 * d + 2 + 1) / 2 : ℝ) = (q : ℝ) ^ ((-1 : ℝ) / 2) := by
  rw [show (1 + 2 * (d : ℝ) + 2 + 1) / 2 = (↑(d + 2 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_natCast, neg_div, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
  simp only [map_div₀, map_neg, map_pow, norm_div, norm_neg, norm_pow, map_halfTwist,
    gauss_norm ι hq hg, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  have he : (q : ℝ) ^ (d + 2) = (Real.sqrt q) ^ (2 * (d + 2)) := by
    rw [pow_mul, Real.sq_sqrt (by positivity)]
  rw [he, inv_pow, ← one_div, div_div, ← pow_add,
    show 4 + d + (d + 1) = 2 * (d + 2) + 1 by omega, pow_succ]
  have : 0 < Real.sqrt q := by positivity
  field_simp

/-- Both pairings have an effective Frobenius trace of dimension exactly
`4 * (d + 1)` for every positive phase exponent. -/
theorem quadratic_pair_stalk_model (hq : q % 4 = 1) (c d : ℕ) (hc : c ≤ 1) (hd : d ≠ 0) :
    ∃ V : FrobeniusModule.{1} E, V.HasWeightsAtMost ι q (-1) ∧
      Module.finrank E V.carrier = 4 * (1 + d) ∧
      ∀ i : ℕ, pairSequence K ι c d i =
        (-1 : E) ^ (d + 1) * LinearMap.trace E _ (V.frobeniusEnd ^ i) := by
  obtain ⟨ψ, hψ⟩ := AddChar.exists_ne_one_of_isAlgClosed K E (by
    rw [ringChar.eq_zero]
    exact (CharP.char_is_prime K (ringChar K)).ne_zero.symm)
  obtain ⟨g, hg⟩ := gauss_data ι hq hψ
  obtain ⟨t, ⟨A, hw, et⟩, he⟩ := controlled_pair ι hq hg hd c hc
  let u := α₀ ^ (4 + d) / (-g 1) ^ (d + 1)
  have hu : u ≠ 0 := div_ne_zero (pow_ne_zero _ (halfTwist K 2 ι).ne_zero)
    (pow_ne_zero _ (neg_ne_zero.mpr (by simpa using hg.ne hq one_ne_zero 1)))
  have hw' := rescale_weight ι hw hu (scaled_weight ι hq hg d)
  let V := A.rescale u
  have ht (i : ℕ) (hi : i ≠ 0) : pairSequence K ι c d i =
      (-1 : E) ^ (d + 1) * LinearMap.trace E _ (V.frobeniusEnd ^ i) := by
    rw [show V = A.rescale u from rfl, FrobeniusModule.trace_frobeniusEnd_rescale_pow _ hu,
      ← et, ← he i hi]
    unfold u
    rw [div_pow, ← pow_mul (-g 1), mul_comm (d + 1) i, pow_mul (-g 1), ← hg.powers,
      ← neg_one_mul (g i), mul_pow]
    have hn := hg.ne hq hi (d + 1)
    have hm := pair_raw ι hq c d hc hi (g i)
    field_simp
    linear_combination -g i * hm
  have h0 := (pair_series ι (K := K) c d).1.eq_zero
    ((Series.trace V (R := ⊤) (fun _ _ ↦ trivial)).scale ((-1 : E) ^ (d + 1))) ht
  have hzero := h0
  rw [(pair_series ι c d).2, pow_zero, LinearMap.trace_one] at h0
  have hr := mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) h0
  refine ⟨V, hw', by exact_mod_cast hr.symm, fun i ↦ ?_⟩
  by_cases hi : i = 0
  · subst i
    exact hzero
  exact ht i hi

end Normalization

section BandBounds

local notation "T" m:max n:max j:max => sumTrace ι (marginalTerms K ι m n j)

variable [DecidableEq K]

/-- The same constant works for both pairings, including phase one. -/
theorem norm_bandPairing (hq : q % 4 = 1) (c d : ℕ) (hc : c ≤ 1) (hd : d ≠ 0) :
    ‖bandPairing K ι c d‖ ≤ 4 * (1 + d) / Real.sqrt q := by
  obtain ⟨V, hw, hr, he⟩ := quadratic_pair_stalk_model ι hq c d hc hd
  have ht := hw.norm_map_trace_frobeniusEnd_pow_le 1
  rw [pow_one, pow_one, neg_div, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow,
    ← div_eq_mul_inv, hr] at ht
  rw [← map_pair_one ι hq c d hc, he 1, pow_one, map_mul, map_pow, map_neg, map_one,
    norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  exact_mod_cast ht

/-- The quadratic pairing input holds uniformly over the allowed fields. -/
theorem quadraticBand_unconditional (hq : q % 4 = 1) : QuadraticBand K ι 4 :=
  ⟨fun c d hc hd ↦ norm_bandPairing ι hq c d hc (by omega)⟩

omit [DecidableEq K] in
/-- An explicit estimate for every quadratic Chebyshev test, with either sign of the phase. -/
theorem norm_quadratic_sumTrace (hq : q % 4 = 1) (m n : ℕ) (j : ℤ) (hm : m + n = 2) :
    ‖(T m n j) 1‖ ≤ 5 * (1 + |(j : ℝ)|) / Real.sqrt q := by
  classical
  by_cases hz : j = 0
  · subst j
    have h := (realizesAtOne_mixed_low ι hq m n 0 (by omega) (by omega)).bound ι
    rcases (by omega : m = 2 ∧ n = 0 ∨ m = 0 ∧ n = 2 ∨ m = 1 ∧ n = 1) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      norm_num [rankBound, Nat.choose] at h ⊢ <;>
      exact h.trans (div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _))
  have hd : j.natAbs ≠ 0 := by omega
  have he : (T m n j) 1 = (T m n (j.natAbs : ℤ)) 1 := by
    rw [Int.natCast_natAbs]
    rcases le_total 0 j with h | h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h, sumTrace_marginalTerms_neg ι hq]
  rw [he, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  have h20 : ‖(T 2 0 (j.natAbs : ℤ)) 1‖ ≤ 5 * (1 + (j.natAbs : ℝ)) / Real.sqrt q := by
    rw [sumTrace_marginalTerms_two_eq_bandPairing ι hq]
    refine (norm_sub_le _ _).trans ((add_le_add (norm_bandPairing ι hq 0 _ (by decide) hd)
      (norm_phasePower_one ι hq _ (by omega))).trans ?_)
    rw [← add_div, Int.natAbs_natCast]
    exact div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
  rcases (by omega : m = 2 ∧ n = 0 ∨ m = 0 ∧ n = 2 ∨ m = 1 ∧ n = 1) with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h20
  · rw [sumTrace_marginalTerms_comm ι hq]
    exact h20
  rw [sumTrace_marginalTerms_cross_eq_bandPairing ι hq]
  exact (norm_bandPairing ι hq 1 _ le_rfl hd).trans
    (div_le_div_of_nonneg_right (by gcongr; norm_num) (Real.sqrt_nonneg _))

open Polynomial Chebyshev

local notation "D" m:max n:max => ((m + 1 : ℝ) * (n + 1 : ℝ))

omit [Fact (ringChar K ≠ 2)] in
/-- The marginal, including the deletion of the exceptional characters, through
total Legendre degree two. The phase exponent is unrestricted. -/
theorem norm_admissible_marginal_through_two
    [Fintype (MulChar K ℂ)] [DecidableEq (MulChar K ℂ)]
    (hq : q % 4 = 1) (m n : ℕ) (j : ℤ) (hne : m ≠ 0 ∨ n ≠ 0 ∨ j ≠ 0)
    (hm : m + n ≤ 2)
    (ha : (Finset.univ.filter (fun η : MulChar K ℂ ↦ η ^ 4 ≠ 1)).Nonempty) :
    let adm := Finset.univ.filter (fun η : MulChar K ℂ ↦ η ^ 4 ≠ 1)
    ‖(adm.card : ℂ)⁻¹ * ∑ η ∈ adm,
      (U ℂ m).eval (mellinSignedSum K hq η / 2) *
      (U ℂ n).eval (mellinSignedSum K hq (η * χ) / 2) * jacobiPhase K hq η ^ j‖ ≤
      48 * (D m n * marginalCost m n j) / Real.sqrt q := by
  intro adm
  rcases hm.eq_or_lt with h | h
  swap
  · refine (norm_admissible_marginal_mixed_low hq m n j hne (.inl (by omega)) ha).trans ?_
    unfold marginalCost
    gcongr
    norm_num
  let : Fact (ringChar K ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hq⟩
  obtain ⟨e⟩ := PadicAlgCl.nonempty_ringHom_complex 2
  let f := sumTrace e (marginalTerms K e m n j)
  have hs (η : MulChar K ℂ) (hη : η ∈ adm) :
      (U ℂ m).eval (mellinSignedSum K hq η / 2) *
        (U ℂ n).eval (mellinSignedSum K hq (η * χ) / 2) * jacobiPhase K hq η ^ j =
      mellinTransform f η := by
    unfold f
    rw [mellinTransform_marginalTerms,
      mellinTransform_phasePower_of_admissible e η hq j (Finset.mem_filter.mp hη).2,
      mellinSignedSum_eq_traceFunction e, mellinSignedSum_eq_traceFunction e]
    rfl
  rw [Finset.sum_congr rfl hs]
  refine (norm_admissible_mean_le f (by positivity) (by positivity)
    (norm_quadratic_sumTrace e hq m n j h)
    (fun η _ ↦ norm_mellinTransform_marginalTerms_le e hq m n j η) ha).trans ?_
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  rcases (by omega : m = 2 ∧ n = 0 ∨ m = 0 ∧ n = 2 ∨ m = 1 ∧ n = 1) with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    norm_num [marginalCost] <;> linarith [abs_nonneg (j : ℝ)]

end BandBounds

local notation "D" m:max n:max => ((m + 1 : ℝ) * (n + 1 : ℝ))
local notation "M" m:max n:max j:max => marginalTerms K ι m n j

section Spectrum

private def IntegralPowers (f : ℕ → E) : Prop :=
  ∃ c : ℂ →₀ ℤ, c 0 = 0 ∧ ∀ i, ι (f i) = c.sum fun z a ↦ (a : ℂ) * z ^ i

namespace IntegralPowers

variable {ι} {f g : ℕ → E}

private lemma zero : IntegralPowers ι (fun _ ↦ 0) := ⟨0, by simp⟩

private lemma add (hf : IntegralPowers ι f) (hg : IntegralPowers ι g) :
    IntegralPowers ι (fun i ↦ f i + g i) := by
  obtain ⟨c, hc, ec⟩ := hf
  obtain ⟨d, hd, ed⟩ := hg
  refine ⟨c + d, by simp [hc, hd], fun i ↦ ?_⟩
  rw [map_add, ec, ed, Finsupp.sum_add_index' (by simp) (by simp [add_mul])]

private lemma sum {I : Type*} (s : Finset I) (f : I → ℕ → E)
    (hf : ∀ x, IntegralPowers ι (f x)) : IntegralPowers ι (fun i ↦ ∑ x ∈ s, f x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (ι := ι))
  | @insert x s hx ih =>
    simp only [Finset.sum_insert hx]
    exact (hf x).add ih

private lemma weighted (a : ℤ) (V : FrobeniusModule.{1} E) :
    IntegralPowers ι (fun i ↦ (a : E) * LinearMap.trace E _ (V.frobeniusEnd ^ i)) := by
  simp_rw [LinearMap.trace_pow_eq_sum_pow_roots_charpoly]
  have h : 0 ∉ V.frobeniusEnd.charpoly.roots :=
    LinearMap.zero_notMem_roots_charpoly (LinearEquiv.isUnit_det' V.frobenius)
  generalize V.frobeniusEnd.charpoly.roots = s at h ⊢
  induction s using Multiset.induction_on with
  | empty => simpa using (zero (ι := ι))
  | cons z s ih =>
    simp only [Multiset.mem_cons, not_or] at h
    simp only [Multiset.map_cons, Multiset.sum_cons, mul_add]
    refine add ?_ (ih h.2)
    refine ⟨Finsupp.single (ι z) a, ?_, fun i ↦ ?_⟩
    · exact Finsupp.single_eq_of_ne (Ne.symm (map_ne_zero_of_mem_nonZeroDivisors _
        ι.injective (mem_nonZeroDivisors_iff_ne_zero.mpr (Ne.symm h.1))))
    rw [Finsupp.sum_single_index (by simp), map_mul, map_pow, map_intCast]

private lemma stalk (A : WeilComplex K 2 (gmScheme K)) (a : ℤ) :
    IntegralPowers ι (fun i ↦ (a : E) * extFn A i (liftUnit i 1)) := by
  obtain ⟨s, hs⟩ := A.exists_finset_isZero_homologySheaf
  let V (b : ℤ) := ((WeilComplex.homologySheaf b).obj A).stalk
    (finitePointOfFieldPoint (gmBasePoint K 1))
  let t (b : ℤ) (i : ℕ) := ((a * (b.negOnePow : ℤ) : ℤ) : E) *
    LinearMap.trace E _ ((V b).frobeniusEnd ^ i)
  have he (i : ℕ) : (a : E) * extFn A i (liftUnit i 1) = ∑ b ∈ s, t b i := by
    rw [extFn, WeilComplex.traceFunction, finsum_eq_sum_of_support_subset _ (s := s),
      Finset.mul_sum]
    · refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hd := Nat.eq_one_of_dvd_one
        (degreeOver_finitePointOfFieldPoint_dvd (gmBasePoint K 1))
      unfold t
      rw [WeilSheaf.traceFunction_eq_trace, finitePoint_lift, hd, Nat.div_one, zsmul_eq_mul,
        Int.cast_mul, mul_assoc]
    intro b hb
    by_contra hn
    exact hb (by simp only [WeilSheaf.traceFunction_eq_zero_of_isZero _ (hs b hn), smul_zero])
  simp_rw [he]
  exact sum s t (fun b ↦ weighted _ (V b))

private lemma combination (A : Combination K 2) (a : ℤ) :
    IntegralPowers ι (fun i ↦ (a : E) * combinationPowerTrace A i) := by
  induction A with
  | nil => simpa [combinationPowerTrace] using (zero (ι := ι))
  | cons b A ih =>
    have h := stalk (ι := ι) b.2 (a * b.1)
    have h1 (i : ℕ) : liftUnit (k := K) i 1 = 1 := map_one _
    simp only [h1, extFn, Int.cast_mul, mul_assoc] at h
    simp only [combinationPowerTrace, List.map_cons, List.sum_cons, mul_add]
    exact h.add ih

end IntegralPowers

private lemma root_bound (s : Finset ℂ) (c : ℂ → ℂ) (B : ℝ)
    (h : ∀ i : ℕ, ‖∑ z ∈ s, c z * z ^ (i + 1)‖ ≤ B) (z : ℂ) (hz : z ∈ s)
    (hc : c z ≠ 0) : ‖z‖ ≤ 1 := by
  classical
  induction s using Finset.strongInductionOn generalizing c B with
  | _ s ih =>
    by_cases ha : ∃ a ∈ s, a ≠ z
    · obtain ⟨a, ha, hne⟩ := ha
      refine ih (s.erase a) (Finset.erase_ssubset ha) (fun x ↦ c x * (x - a))
        (B + ‖a‖ * B) ?_ (Finset.mem_erase.mpr ⟨hne.symm, hz⟩)
        (mul_ne_zero hc (sub_ne_zero.mpr hne.symm))
      intro i
      rw [Finset.sum_erase_eq_sub ha, sub_self, mul_zero, zero_mul, sub_zero]
      have he (x : ℂ) : c x * (x - a) * x ^ (i + 1) =
          c x * x ^ (i + 1 + 1) - a * (c x * x ^ (i + 1)) := by ring
      simp_rw [he, Finset.sum_sub_distrib, ← Finset.mul_sum]
      refine (norm_sub_le _ _).trans (add_le_add (h (i + 1)) ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (h i) (norm_nonneg _)
    push Not at ha
    have hs : s = {z} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hz, ha⟩
    subst s
    simp only [Finset.sum_singleton, norm_mul, norm_pow] at h
    by_contra! ht
    obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt (B / ‖c z‖) ht
    have hp := (div_lt_iff₀' (norm_pos_iff.mpr hc)).mp
      (hi.trans_le (pow_le_pow_right₀ ht.le (Nat.le_succ i)))
    exact (h i).not_gt hp

/-- The shifted marginal trace is an integral sum of exponentials. -/
theorem exists_marginalSpectrum (m n : ℕ) (j : ℤ) :
    ∃ c : ℂ →₀ ℤ, c 0 = 0 ∧ ∀ i,
      (-1 : ℂ) ^ (m + n + j.natAbs + 1) * ι (combinationPowerTrace (M m n j) i) =
        c.sum fun z a ↦ (a : ℂ) * z ^ i := by
  simpa only [IntegralPowers, map_mul, map_intCast, Int.cast_pow, Int.cast_neg, Int.cast_one,
    map_pow, map_neg, map_one] using
    IntegralPowers.combination (ι := ι) (M m n j) ((-1) ^ (m + n + j.natAbs + 1))

/-- The signed Frobenius multiplicities of the virtual identity stalk, with
the sign chosen so that the expected middle degree contributes positively. -/
def marginalSpectrum (K : Type) [Field K] [Fintype K] [Fact (ringChar K ≠ 2)]
    (ι : E →+* ℂ) (m n : ℕ) (j : ℤ) : ℂ →₀ ℤ :=
  (exists_marginalSpectrum ι (K := K) m n j).choose

local notation "S" m:max n:max j:max => marginalSpectrum K ι m n j

/-- The expansion includes power zero, so its signed mass is fixed. -/
theorem marginalSpectrum_powers (m n : ℕ) (j : ℤ) (i : ℕ) :
    (-1 : ℂ) ^ (m + n + j.natAbs + 1) * ι (combinationPowerTrace (M m n j) i) =
      ∑ z ∈ (S m n j).support, ((S m n j) z : ℂ) * z ^ i :=
  (exists_marginalSpectrum ι (K := K) m n j).choose_spec.2 i

/-- Exact signed mass after equal eigenvalues in different degrees cancel. -/
theorem marginalSpectrum_mass (m n : ℕ) (j : ℤ) :
    ∑ z ∈ (S m n j).support, (S m n j) z =
      (rankBound m n j : ℤ) - (m + 1 : ℤ) * (n + 1 : ℤ) := by
  have h := marginalSpectrum_powers ι (K := K) m n j 0
  rw [(combination_series _).2, combinationEuler_marginalTerms, map_intCast] at h
  simp only [pow_zero, mul_one] at h
  push_cast at h
  rw [pow_succ] at h
  apply Int.cast_injective (α := ℂ)
  push_cast
  rw [← h]
  have he : ((-1 : ℂ) ^ (m + n + j.natAbs)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]
    simp
  linear_combination -((m + 1 : ℂ) * (n + 1) - rankBound m n j) * he

/-- No surviving eigenvalue has positive weight. Mellin inversion uniformly
bounds all positive powers, including over arbitrarily large extensions. -/
theorem marginalSpectrum_support (hq : q % 4 = 1) (m n : ℕ) (j : ℤ) {z : ℂ}
    (hz : z ∈ (S m n j).support) : z ≠ 0 ∧ ‖z‖ ≤ 1 := by
  constructor
  · rintro rfl
    exact Finsupp.mem_support_iff.mp hz
      (exists_marginalSpectrum ι (K := K) m n j).choose_spec.1
  refine root_bound _ (fun z ↦ ((S m n j) z : ℂ)) (D m n) ?_ z hz
    (Int.cast_ne_zero.mpr (Finsupp.mem_support_iff.mp hz))
  intro i
  have he := extension_card hq (Nat.succ_ne_zero i)
  have : Fact (ringChar (L (i + 1)) ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four he⟩
  rw [← marginalSpectrum_powers, combinationPowerTrace_extension ι (Nat.succ_ne_zero i)]
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  exact norm_one_le_of_mellinTransform (norm_mellinTransform_marginalTerms_le ι he m n j)

open Filter Topology

private lemma mean_geometric (a z : ℂ) (hz : ‖z‖ ≤ 1) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, (a * z ^ i).re)
      atTop (𝓝 (if z = 1 then a.re else 0)) := by
  by_cases h : z = 1
  · simpa [h] using (tendsto_const_nhds (x := a.re) (f := atTop (α := ℕ))).cesaro
  rw [ite_eq_right h]
  have ht : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * (‖a‖ * (2 / ‖z - 1‖))) atTop (𝓝 0) := by
    simpa [one_div] using
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (‖a‖ * (2 / ‖z - 1‖))
  refine squeeze_zero_norm (fun N ↦ ?_) ht
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (N : ℝ)⁻¹),
    ← Complex.re_sum, ← Finset.mul_sum, geom_sum_eq h]
  refine mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans ?_) (by positivity)
  rw [norm_mul, norm_div]
  gcongr
  have hN : ‖z‖ ^ N ≤ 1 := pow_le_one₀ (norm_nonneg _) hz
  exact (norm_sub_le _ _).trans (by rw [norm_pow, norm_one]; linarith)

private lemma square_expansion (s : Finset ℂ) (c : ℂ → ℤ) (i : ℕ) :
    ‖∑ z ∈ s, (c z : ℂ) * z ^ i‖ ^ 2 =
      ∑ z ∈ s, ∑ w ∈ s, (((c z : ℂ) * c w) * (z * star w) ^ i).re := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.ofReal_re (Complex.normSq _),
    ← Complex.mul_conj]
  simp only [Complex.star_def, map_sum, map_mul, map_intCast, map_pow, Finset.sum_mul,
    Finset.mul_sum, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
  rw [mul_pow, mul_mul_mul_comm]

private lemma mean_square (s : Finset ℂ) (c : ℂ → ℤ) (hs : ∀ z ∈ s, ‖z‖ ≤ 1) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N,
      ‖∑ z ∈ s, (c z : ℂ) * z ^ i‖ ^ 2) atTop
        (𝓝 (∑ z ∈ s with ‖z‖ = 1, (c z : ℝ) ^ 2)) := by
  let t (z w : ℂ) := if z * star w = 1 then ((c z : ℂ) * c w).re else 0
  have he (z : ℂ) (hz : z ∈ s) :
      ∑ w ∈ s, t z w = if ‖z‖ = 1 then (c z : ℝ) ^ 2 else 0 := by
    have eq (w : ℂ) (hw : w ∈ s) (h : z * star w = 1) : ‖z‖ = 1 ∧ w = z := by
      have hn := congrArg norm h
      rw [norm_mul, norm_star, norm_one] at hn
      have h₁ := le_antisymm (hs z hz) (by nlinarith [hs w hw, norm_nonneg z])
      refine ⟨h₁, star_injective (mul_left_cancel₀ (a := z) (norm_pos_iff.mp (by linarith)) ?_)⟩
      rw [h, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, h₁]
      norm_num
    rw [Finset.sum_eq_single_of_mem z hz (fun w hw h ↦ ite_eq_right (fun a ↦ h (eq w hw a).2))]
    by_cases h : ‖z‖ = 1
    · simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, h, sq]
    rw [ite_eq_right h, ite_eq_right (fun a ↦ h (eq z hz a).1)]
  rw [Finset.sum_filter, ← Finset.sum_congr (s₁ := s) rfl he]
  let u (z w : ℂ) (i : ℕ) := (((c z : ℂ) * c w) * (z * star w) ^ i).re
  have ht : Tendsto (fun N : ℕ ↦ ∑ z ∈ s, ∑ w ∈ s,
      (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, u z w i) atTop (𝓝 (∑ z ∈ s, ∑ w ∈ s, t z w)) := by
    refine tendsto_finsetSum _ fun z hz ↦ tendsto_finsetSum _ fun w hw ↦ mean_geometric _ _ ?_
    rw [norm_mul, norm_star]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hs w hw)).trans (hs z hz)
  refine ht.congr fun N ↦ ?_
  simp_rw [square_expansion, ← Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.range N)]
  exact congrArg (_ * ·) (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)

/-- The long-run mean square over extension degrees detects exactly the
uncancelled weight-zero part of the virtual stalk. -/
theorem marginalSpectrum_mean_square (hq : q % 4 = 1) (m n : ℕ) (j : ℤ) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N,
      ‖ι (combinationPowerTrace (M m n j) i)‖ ^ 2) atTop
      (𝓝 (∑ z ∈ (S m n j).support with ‖z‖ = 1, ((S m n j) z : ℝ) ^ 2)) := by
  have h := mean_square (S m n j).support (S m n j)
    (fun _ hz ↦ (marginalSpectrum_support ι hq m n j hz).2)
  simpa only [← marginalSpectrum_powers, norm_mul, norm_pow, norm_neg, norm_one,
    one_pow, one_mul] using h

end Spectrum

section PhaseOrthogonality

open Polynomial Chebyshev Filter Topology

private lemma bessel {I : Type} [Fintype I] [Nonempty I] (s : Finset ℤ)
    (f : I → ℂ) (g : ℤ → I → ℂ) (u : ℤ → ℂ) (B : ℝ) (ε : ℤ → ℤ → ℝ)
    (hf : ∀ x, ‖f x‖ ≤ B) (hu : ∀ j, ‖u j‖ ≤ B)
    (he : ∀ j, ∑ x, f x * g j x = (Fintype.card I : ℂ) * u j)
    (hg : ∀ a b, 0 ≤ ε a b ∧ ‖∑ x, g a x * star (g b x)‖ ≤
      (Fintype.card I : ℝ) * ((if b = a then 1 else 0) + ε a b)) :
    ∑ j ∈ s, ‖u j‖ ^ 2 ≤ B ^ 2 + ∑ a ∈ s, ∑ b ∈ s, B ^ 2 * ε a b := by
  let w (j : ℤ) (x : I) := star (u j) * g j x
  let W (x : I) := ∑ j ∈ s, w j x
  let N : ℝ := Fintype.card I
  have hn : 0 < N := by unfold N; positivity
  have h₁ : ∑ x, (f x * W x).re = N * ∑ j ∈ s, ‖u j‖ ^ 2 := by
    simp only [W, w, Finset.mul_sum, Complex.re_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Complex.re_sum]
    simp_rw [mul_left_comm (f _) (star (u j)), ← Finset.mul_sum, he]
    rw [mul_left_comm, mul_comm (star (u j)), Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
    rw [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero,
      Complex.ofReal_re]
  have h₂ : ∑ x, ‖W x‖ ^ 2 ≤
      N * (∑ a ∈ s, ‖u a‖ ^ 2 + ∑ a ∈ s, ∑ b ∈ s, B ^ 2 * ε a b) := by
    have ht (x : I) : ‖W x‖ ^ 2 =
        ∑ a ∈ s, ∑ b ∈ s, (w a x * star (w b x)).re := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.ofReal_re (Complex.normSq _),
        ← Complex.mul_conj]
      simp only [W, Complex.star_def, map_sum, Finset.sum_mul, Finset.mul_sum, Complex.re_sum]
      rw [Finset.sum_comm]
    simp_rw [ht]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun a ha ↦ ?_
    have hi : ∑ b ∈ s, (if b = a then ‖u a‖ ^ 2 else 0) = ‖u a‖ ^ 2 := by simp [ha]
    rw [Finset.sum_comm, ← hi, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ ↦ ?_
    have hx (x : I) : w a x * star (w b x) =
        (star (u a) * u b) * (g a x * star (g b x)) := by
      unfold w
      rw [star_mul, star_star]
      ring
    rw [← Complex.re_sum]
    simp_rw [hx, ← Finset.mul_sum]
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, norm_mul, norm_star]
    refine (mul_le_mul_of_nonneg_left (hg a b).2 (by positivity)).trans ?_
    rw [mul_left_comm, mul_add]
    apply mul_le_mul_of_nonneg_left _ hn.le
    apply add_le_add
    · split <;> simp_all only [mul_one, mul_zero, sq, le_refl]
    apply mul_le_mul_of_nonneg_right _ (hg a b).1
    rw [sq]
    exact mul_le_mul (hu a) (hu b) (norm_nonneg _) ((norm_nonneg _).trans (hu a))
  have h₃ : ∑ x, 2 * (f x * W x).re ≤ ∑ x, (B ^ 2 + ‖W x‖ ^ 2) := by
    refine Finset.sum_le_sum fun x _ ↦ ?_
    have h := Complex.normSq_nonneg (f x - star (W x))
    rw [Complex.normSq_sub, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
      norm_star, ← Complex.star_def, star_star] at h
    linarith [pow_le_pow_left₀ (norm_nonneg _) (hf x) 2]
  rw [← Finset.mul_sum, h₁, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ] at h₃
  apply (mul_le_mul_iff_right₀ hn).mp
  unfold N at *
  linarith

variable [DecidableEq K]

local notation "P" j:max => mellinTransform (trace ι (phasePower K ι j))
local notation "T" m:max n:max j:max => sumTrace ι (M m n j)

private lemma phase_correlation [Fintype (MulChar K ℂ)]
    (hq : q % 4 = 1) (a b : ℤ) :
    ‖∑ η, (P a) η * star ((P b) η)‖ ≤ (Fintype.card (MulChar K ℂ) : ℝ) *
      ((if b = a then 1 else 0) + ((a - b).natAbs + 16 : ℝ) / Real.sqrt q) := by
  classical
  let N : ℝ := Fintype.card (MulChar K ℂ)
  have hN : (q : ℝ) ≤ 2 * N := by
    have ht : Fintype.card (MulChar K ℂ) = q - 1 :=
      (Fintype.card_congr (MulChar.mulEquiv_units K ℂ).some.toEquiv).trans (Fintype.card_units K)
    have hq' := Fintype.one_lt_card (α := K)
    unfold N
    exact_mod_cast (show q ≤ 2 * Fintype.card (MulChar K ℂ) by omega)
  have h₁ (η : MulChar K ℂ) : ‖(P a) η * star ((P b) η)‖ ≤ 1 := by
    rw [norm_mul, norm_star]
    exact (mul_le_of_le_one_right (norm_nonneg _) (norm_mellinTransform_phasePower_le ι hq b η)
      ).trans (norm_mellinTransform_phasePower_le ι hq a η)
  by_cases hab : b = a
  · rw [ite_eq_left hab]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun η _ ↦ h₁ η)).trans ?_)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  rw [ite_eq_right hab, zero_add]
  let e (η : MulChar K ℂ) := (P a) η * star ((P b) η) - (P (a - b)) η
  have h₂ (η : MulChar K ℂ) (hη : η ^ 4 ≠ 1) : e η = 0 := by
    have hm := Mellin.jacobiPhase_mul_twist K hq hη
    have hc : star (jacobiPhase K hq η) = (jacobiPhase K hq η)⁻¹ := by
      rw [← eq_inv_of_mul_eq_one_right hm, Complex.star_def, jacobiPhase, jacobiPhase,
        map_div₀, jacobi_conj, jacobi_inv_twist hq, Complex.conj_ofReal]
    simp only [e, mellinTransform_phasePower_of_admissible ι η hq _ hη, star_zpow₀, hc,
      inv_zpow, zpow_sub₀ (left_ne_zero_of_mul_eq_one hm), div_eq_mul_inv, sub_self]
  have h₃ : ‖∑ η, e η‖ ≤ 8 := by
    have hcyc : IsCyclic (MulChar K ℂ) :=
      (MulChar.mulEquiv_units K ℂ).some.isCyclic.mpr inferInstance
    have hb : (Finset.univ.filter (fun η : MulChar K ℂ ↦ η ^ 4 = 1)).card ≤ 4 :=
      IsCyclic.card_pow_eq_one_le (by decide)
    rw [← Finset.sum_subset (Finset.filter_subset (fun η : MulChar K ℂ ↦ η ^ 4 = 1)
      Finset.univ) (fun η hη hn ↦ h₂ η (fun h ↦ hn (Finset.mem_filter.mpr ⟨hη, h⟩)))]
    have hu (η : MulChar K ℂ) : ‖e η‖ ≤ 2 :=
      (norm_sub_le _ _).trans ((add_le_add (h₁ η)
        (norm_mellinTransform_phasePower_le ι hq (a - b) η)).trans (by norm_num))
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun η _ ↦ hu η)).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    linarith [show (↑(Finset.univ.filter (fun η : MulChar K ℂ ↦ η ^ 4 = 1)).card : ℝ) ≤ 4 by
      exact_mod_cast hb]
  simp only [e, Finset.sum_sub_distrib, sum_mellinTransform] at h₃
  have hs := Real.sqrt_le_self_iff.mpr (Or.inr (show 1 ≤ (q : ℝ) by
    exact_mod_cast Fintype.card_pos (α := K)))
  have hp := norm_phasePower_one ι hq (a - b) (sub_ne_zero.mpr (Ne.symm hab))
  have ht := mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (Fintype.card (MulChar K ℂ)) (α := ℝ))
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add h₃
    (show _ ≤ (Fintype.card (MulChar K ℂ) : ℝ) * ((a - b).natAbs / Real.sqrt q) from ?_)).trans ?_)
  · rw [norm_mul, Complex.norm_natCast]
    exact ht.trans (by gcongr; linarith)
  rw [add_div, mul_add, add_comm]
  apply add_le_add le_rfl
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  unfold N at hN
  linarith

omit [DecidableEq K] in
private lemma phase_bessel (hq : q % 4 = 1) (m n : ℕ) (s : Finset ℤ) :
    ∑ j ∈ s, ‖(T m n j) 1‖ ^ 2 ≤ (D m n) ^ 2 +
      (∑ a ∈ s, ∑ b ∈ s, (D m n) ^ 2 * ((a - b).natAbs + 16 : ℝ)) / Real.sqrt q := by
  classical
  let := Fintype.ofFinite (MulChar K ℂ)
  let f (η : MulChar K ℂ) := (U ℂ m).eval (twistedMellin ι η / 2) *
    (U ℂ n).eval (twistedMellin ι (η * χ) / 2)
  simp_rw [Finset.sum_div, mul_div_assoc]
  refine bessel s f (fun j ↦ P j) (fun j ↦ (T m n j) 1) (D m n)
    (fun a b ↦ ((a - b).natAbs + 16 : ℝ) / Real.sqrt q) ?_ ?_ ?_
    (fun a b ↦ ⟨by positivity, phase_correlation ι hq a b⟩)
  · intro η
    unfold f
    rw [norm_mul]
    exact mul_le_mul (norm_U_twistedMellin_le ι hq η m)
      (norm_U_twistedMellin_le ι hq (η * χ) n) (norm_nonneg _) (by positivity)
  · exact fun j ↦ norm_one_le_of_mellinTransform
      (norm_mellinTransform_marginalTerms_le ι hq m n j)
  intro j
  rw [← sum_mellinTransform]
  exact Finset.sum_congr rfl fun η _ ↦ (mellinTransform_marginalTerms ι η m n j).symm

local notation "S" m:max n:max j:max => marginalSpectrum K ι m n j

omit [DecidableEq K] in
/-- Bessel's inequality across all phase exponents, followed by Cesàro averaging
over extension degrees. This holds even for arbitrarily high Legendre degrees. -/
theorem marginalSpectrum_unit_bound (hq : q % 4 = 1) (m n : ℕ) (s : Finset ℤ) :
    ∑ j ∈ s, ∑ z ∈ (S m n j).support with ‖z‖ = 1, ((S m n j) z : ℝ) ^ 2 ≤
      (D m n) ^ 2 := by
  let f (j : ℤ) (i : ℕ) := ‖ι (combinationPowerTrace (M m n j) i)‖ ^ 2
  let C := ∑ a ∈ s, ∑ b ∈ s, (D m n) ^ 2 * ((a - b).natAbs + 16 : ℝ)
  let g (i : ℕ) := if i = 0 then ∑ j ∈ s, f j i else
    (D m n) ^ 2 + C / Real.sqrt ((q : ℝ) ^ i)
  have hg : Tendsto g atTop (𝓝 ((D m n) ^ 2)) := by
    have hq' : 1 < (q : ℝ) := by exact_mod_cast Fintype.one_lt_card (α := K)
    have ht := (tendsto_const_nhds (x := C)).div_atTop
      (Real.tendsto_sqrt_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt hq'))
    rw [← add_zero ((D m n) ^ 2)]
    refine (ht.const_add _).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with i hi
    simp [g, hi.ne']
  have he (i : ℕ) : ∑ j ∈ s, f j i ≤ g i := by
    by_cases hi : i = 0
    · simp [g, hi]
    have h := extension_card hq hi
    have : Fact (ringChar (L i) ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four h⟩
    simpa only [g, ite_eq_right hi, f, combinationPowerTrace_extension ι hi,
      norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, ext_card hi,
      Nat.cast_pow] using phase_bessel ι h m n s
  have ht := tendsto_finsetSum s (fun j _ ↦ marginalSpectrum_mean_square ι hq m n j)
  refine le_of_tendsto_of_tendsto ht hg.cesaro (Eventually.of_forall fun N ↦ ?_)
  dsimp only
  rw [← Finset.mul_sum, Finset.sum_comm]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ he i) (by positivity)

omit [DecidableEq K] in
/-- For fixed degrees, at most `((m+1)(n+1))²` exponents can have any
surviving eigenvalue of modulus one. -/
theorem card_unit_phases_le (hq : q % 4 = 1) (m n : ℕ) (s : Finset ℤ)
    (hs : ∀ j ∈ s, ∃ z ∈ (S m n j).support, ‖z‖ = 1) :
    s.card ≤ ((m + 1) * (n + 1)) ^ 2 := by
  suffices h : (s.card : ℝ) ≤ (D m n) ^ 2 by exact_mod_cast h
  refine le_trans ?_ (marginalSpectrum_unit_bound ι hq m n s)
  refine (show (s.card : ℝ) = ∑ _ ∈ s, (1 : ℝ) by simp).le.trans ?_
  refine Finset.sum_le_sum fun j hj ↦ ?_
  obtain ⟨z, hz, hn⟩ := hs j hj
  have ha : 1 ≤ |(S m n j) z| := Int.one_le_abs (Finsupp.mem_support_iff.mp hz)
  have hb : (1 : ℝ) ≤ |((S m n j) z : ℝ)| := by exact_mod_cast ha
  refine le_trans ?_ (Finset.single_le_sum (f := fun w ↦ ((S m n j) w : ℝ) ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_filter.mpr ⟨hz, hn⟩))
  nlinarith [sq_abs ((S m n j) z : ℝ)]

end PhaseOrthogonality

section Cubic

open Polynomial Chebyshev Filter Topology

private lemma disk_step (a : ℝ) (z u : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖(a : ℂ) + z * u‖ ^ 2 ≤ a ^ 2 + 2 * a * (z * u).re + ‖u‖ ^ 2 := by
  have h : ‖z * u‖ ≤ ‖u‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg u) hz
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.conj_re]
  linarith [pow_le_pow_left₀ (norm_nonneg _) h 2]

/-- Harmonic extension of the squared modulus of the polynomial with
coefficients `1,2,3,3,2,1`. Its first harmonic is more than 7/4 of its mean. -/
private lemma disk_positive (z : ℂ) (hz : ‖z‖ ≤ 1) :
    0 ≤ 28 + 50 * z.re + 36 * (z ^ 2).re + 20 * (z ^ 3).re +
      8 * (z ^ 4).re + 2 * (z ^ 5).re := by
  let u₁ : ℂ := 2 + z
  let u₂ : ℂ := 3 + z * u₁
  let u₃ : ℂ := 3 + z * u₂
  let u₄ : ℂ := 2 + z * u₃
  have h₁ : ‖u₁‖ ^ 2 ≤ 5 + 4 * z.re := by
    have h := disk_step 2 z 1 hz
    norm_num [u₁] at h ⊢
    linarith
  have h₂ := disk_step 3 z u₁ hz
  have h₃ := disk_step 3 z u₂ hz
  have h₄ := disk_step 2 z u₃ hz
  have h₅ := disk_step 1 z u₄ hz
  norm_num [-Complex.mul_re] at h₂ h₃ h₄ h₅
  have he : (6 * (z * u₁).re + 6 * (z * u₂).re + 4 * (z * u₃).re + 2 * (z * u₄).re) =
      46 * z.re + 36 * (z ^ 2).re + 20 * (z ^ 3).re + 8 * (z ^ 4).re + 2 * (z ^ 5).re := by
    have e : (6 : ℂ) * (z * u₁) + 6 * (z * u₂) + 4 * (z * u₃) + 2 * (z * u₄) =
        46 * z + 36 * z ^ 2 + 20 * z ^ 3 + 8 * z ^ 4 + 2 * z ^ 5 := by
      unfold u₄ u₃ u₂ u₁
      ring
    simpa using congrArg Complex.re e
  linarith only [sq_nonneg ‖1 + z * u₄‖, h₁, h₂, h₃, h₄, h₅, he]

private lemma disk_odd (z : ℂ) (hz : ‖z‖ ≤ 1) :
    |50 * z.re + 20 * (z ^ 3).re + 2 * (z ^ 5).re| ≤
      28 + 36 * (z ^ 2).re + 8 * (z ^ 4).re := by
  have h := disk_positive (-z) (by rwa [norm_neg])
  norm_num [neg_pow] at h
  exact abs_le.mpr ⟨by linarith [disk_positive z hz], by linarith⟩

private def realTest (m n : ℕ) (x y : ℝ) : ℝ :=
  ((U ℝ m).eval (x / 2)) * ((U ℝ n).eval (y / 2))

private lemma cubic_majorant (m n : ℕ) (hm : m + n = 3) (hn : n ≤ m) :
    ∃ a b c : ℝ, |a| ≤ 1 ∧ |b| ≤ 1 ∧ |c| ≤ 1 ∧
      ∀ x y : ℝ, |x| ≤ 2 → |realTest m n x y + a * realTest 1 0 x y| ≤
        7 / 4 + b * realTest 2 0 x y + c * realTest 0 2 x y := by
  have h₂ (x : ℝ) : (U ℝ 2).eval (x / 2) = x ^ 2 - 1 := by rw [U_two]; simp; ring
  have h₃ (x : ℝ) : (U ℝ 3).eval (x / 2) = x ^ 3 - 2 * x := by
    rw [show (3 : ℤ) = 1 + 2 by decide, U_add_two]
    norm_num [U_two]
    ring
  rcases (by omega : m = 3 ∧ n = 0 ∨ m = 2 ∧ n = 1) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨1/4, 1, 0, by norm_num, by norm_num, by norm_num, fun x y hx ↦ ?_⟩
    norm_num [realTest, h₂, h₃]
    obtain ⟨h, h'⟩ := abs_le.mp hx
    apply abs_le.mpr
    constructor
    · linarith [mul_nonneg (show 0 ≤ 2 + x by linarith) (sq_nonneg (x - 1/2))]
    linarith [mul_nonneg (show 0 ≤ 2 - x by linarith) (sq_nonneg (x + 1/2))]
  refine ⟨0, 1/2, 1, by norm_num, by norm_num, by norm_num, fun x y hx ↦ ?_⟩
  norm_num [realTest, h₂, -abs_mul]
  have h : 0 ≤ x ^ 2 * (4 - x ^ 2) := by
    have := pow_le_pow_left₀ (abs_nonneg _) hx 2
    rw [sq_abs] at this
    exact mul_nonneg (sq_nonneg _) (by linarith)
  apply abs_le.mpr
  constructor
  · linarith [sq_nonneg (x ^ 2 - 1 + 2 * y)]
  linarith [sq_nonneg (x ^ 2 - 1 - 2 * y)]

local notation "T" m:max n:max j:max => (sumTrace ι (M m n j) 1)

private lemma real_test_average [DecidableEq K] [Fintype (MulChar K ℂ)]
    (hq : q % 4 = 1) (m n j : ℕ) :
    ((∑ η : MulChar K ℂ, realTest m n (mellinSignedSum K hq η).re
        (mellinSignedSum K hq (η * χ)).re * (jacobiPhase K hq η ^ j).re : ℝ) : ℂ) =
      Fintype.card (MulChar K ℂ) * (T m n (j : ℤ)) := by
  have h (η : MulChar K ℂ) :
      ((mellinSignedSum K hq η).re : ℂ) = twistedMellin ι η := by
    have e : mellinSignedSum K hq η = twistedMellin ι η := mellinSignedSum_eq_traceFunction ι hq η
    rw [← e]
    exact Complex.conj_eq_iff_re.mp (mellinSignedSum_real_of_quad hq η)
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
  conv_rhs =>
    rw [two_mul]
    arg 2
    rw [← sumTrace_marginalTerms_neg ι hq]
  rw [← sum_mellinTransform, ← sum_mellinTransform, ← Finset.sum_add_distrib,
    Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun η _ ↦ ?_
  have ht : (starRingEnd ℂ) (jacobiPhase K hq η) = jacobiPhase K hq (η * χ) := by
    rw [jacobiPhase, map_div₀, jacobi_conj, jacobi_inv_twist hq, Complex.conj_ofReal, jacobiPhase]
  rw [Complex.ofReal_mul, mul_left_comm, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul,
    ← Complex.add_conj, map_pow, ht, realTest, Complex.ofReal_mul, complex_ofReal_eval_U,
    complex_ofReal_eval_U, Complex.ofReal_div, Complex.ofReal_div, h, h, Complex.ofReal_ofNat,
    mellinTransform_marginalTerms, mellinTransform_marginalTerms, ← mul_add,
    mellinTransform_phasePower ι η hq, mellinTransform_phasePower ι η hq,
    Int.natAbs_neg, Int.natAbs_natCast, ite_eq_right (by omega : ¬ (j : ℤ) < 0)]
  by_cases hj : j = 0
  · simp [hj]
  rw [ite_eq_left (by omega : -(j : ℤ) < 0)]

private lemma cubic_small {I : Type} [Fintype I] (x y : I → ℝ) (z : I → ℂ)
    (hx : ∀ i, |x i| ≤ 2) (hz : ∀ i, ‖z i‖ ≤ 1) (m n : ℕ) (hm : m + n = 3) (hn : n ≤ m)
    (R : ℕ → ℕ → ℕ → ℝ)
    (eR : ∀ a b k, R a b k = ∑ i, realTest a b (x i) (y i) * (z i ^ k).re)
    (hR : ∀ a b k, k ≤ 5 → a + b ≤ 2 → a ≠ 0 ∨ b ≠ 0 ∨ k ≠ 0 →
      |R a b k| ≤ Fintype.card I / (10000 : ℝ))
    (h₃ : |R m n 3| ≤ Fintype.card I / (10000 : ℝ))
    (h₅ : |R m n 5| ≤ Fintype.card I / (10000 : ℝ)) :
    |R m n 1| ≤ (Fintype.card I : ℝ) * (99 / 100) := by
  obtain ⟨a, b, c, ha, hb, hc, he⟩ := cubic_majorant m n hm hn
  let F (i : I) := realTest m n (x i) (y i) + a * realTest 1 0 (x i) (y i)
  let G (i : I) := 7 / 4 + b * realTest 2 0 (x i) (y i) + c * realTest 0 2 (x i) (y i)
  let u (k : ℕ) : ℝ := ∑ i, F i * (z i ^ k).re
  let v (k : ℕ) : ℝ := ∑ i, G i * (z i ^ k).re
  have huv : |50 * u 1 + 20 * u 3 + 2 * u 5| ≤ 28 * v 0 + 36 * v 2 + 8 * v 4 := by
    simp only [u, v, Finset.mul_sum, ← Finset.sum_add_distrib, pow_one, pow_zero,
      Complex.one_re, mul_one]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    have hd := disk_odd (z i) (hz i)
    have hf : |F i| ≤ G i := he _ _ (hx i)
    have h := mul_le_mul hf hd (abs_nonneg _) ((abs_nonneg _).trans hf)
    rw [← abs_mul] at h
    convert h using 1
    · congr 1
      ring
    ring
  let N : ℝ := Fintype.card I
  have hu (k : ℕ) (hk : k ≤ 5) : |u k - R m n k| ≤ N / 10000 := by
    have h := mul_le_of_le_one_left (abs_nonneg (R 1 0 k)) ha
    rw [← abs_mul] at h
    refine le_trans ?_ (h.trans (hR 1 0 k hk (by decide) (by omega)))
    simp only [u, F, eR, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum,
      add_sub_cancel_left, le_refl]
  have hv (k : ℕ) (hk : k ≤ 5) : v k ≤ 7/4 * R 0 0 k + 2 * (N / 10000) := by
    have h₁ := mul_le_of_le_one_left (abs_nonneg (R 2 0 k)) hb
    have h₂ := mul_le_of_le_one_left (abs_nonneg (R 0 2 k)) hc
    rw [← abs_mul] at h₁ h₂
    have hv' : v k = 7/4 * R 0 0 k + b * R 2 0 k + c * R 0 2 k := by
      have h0 (a b : ℝ) : realTest 0 0 a b = 1 := by simp [realTest]
      simp only [v, G, eR, h0, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum,
        one_mul]
    rw [hv']
    unfold N
    linarith only [(abs_le.mp (h₁.trans (hR 2 0 k hk (by decide) (by omega)))).2,
      (abs_le.mp (h₂.trans (hR 0 2 k hk (by decide) (by omega)))).2]
  have h0 : R 0 0 0 = N := by simp [eR, realTest, N]
  have ht := hv 0 (by decide)
  rw [h0] at ht
  have hv' (k : ℕ) (hk : k ≤ 5) (hne : k ≠ 0) : v k ≤ 4 * (N / 10000) := by
    have ht : R 0 0 k ≤ N / 10000 := (abs_le.mp (hR 0 0 k hk (by decide) (by omega))).2
    linarith only [hv k hk, ht, show 0 ≤ N by unfold N; positivity]
  have h₃' : |R m n 3| ≤ N / 10000 := h₃
  have h₅' : |R m n 5| ≤ N / 10000 := h₅
  change |R m n 1| ≤ N * (99 / 100)
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp huv, ht,
    hv' 2 (by decide) (by decide), hv' 4 (by decide) (by decide),
    abs_le.mp (hu 1 (by decide)), abs_le.mp (hu 3 (by decide)),
    abs_le.mp (hu 5 (by decide)), abs_le.mp h₃', abs_le.mp h₅',
    show 0 ≤ N by unfold N; positivity]

private lemma cubic_push (hq : q % 4 = 1) (m n d : ℕ) (hm : m + n = 3) (hn : n ≤ m)
    (hd : d ≠ 0) (hq' : 50000 * (1 + 5 * (d : ℝ)) ≤ Real.sqrt q)
    (h₃ : ‖sumTrace ι (marginalTerms K ι m n (↑(d * 3) : ℤ)) 1‖ ≤ 1 / 10000)
    (h₅ : ‖sumTrace ι (marginalTerms K ι m n (↑(d * 5) : ℤ)) 1‖ ≤ 1 / 10000) :
    ‖T m n (d : ℤ)‖ ≤ 99 / 100 := by
  classical
  let := Fintype.ofFinite (MulChar K ℂ)
  let x (η : MulChar K ℂ) := (mellinSignedSum K hq η).re
  let y (η : MulChar K ℂ) := x (η * χ)
  let z (η : MulChar K ℂ) := jacobiPhase K hq η ^ d
  let R (a b k : ℕ) := ∑ η, realTest a b (x η) (y η) * (z η ^ k).re
  let N : ℝ := Fintype.card (MulChar K ℂ)
  have hr (a b k : ℕ) : |R a b k| = N * ‖T a b (↑(d * k) : ℤ)‖ := by
    have h := congrArg norm (real_test_average ι hq a b (d * k))
    rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_natCast] at h
    simp only [pow_mul] at h
    exact h
  have hx (η : MulChar K ℂ) : |x η| ≤ 2 :=
    (Complex.abs_re_le_norm _).trans (norm_mellinSignedSum_le_two hq η)
  have hz (η : MulChar K ℂ) : ‖z η‖ ≤ 1 := by
    unfold z
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (norm_jacobiPhase_le_one hq η)
  have hN : 0 < N := by unfold N; positivity
  apply (mul_le_mul_iff_right₀ hN).mp
  rw [← mul_one d, ← hr]
  refine cubic_small x y z hx hz m n hm hn R (fun _ _ _ ↦ rfl) ?_ ?_ ?_
  · intro a b k hk hab hne
    rw [hr]
    change N * _ ≤ N / 10000
    rw [← mul_one_div]
    apply mul_le_mul_of_nonneg_left _ hN.le
    have ht : |((↑(d * k) : ℤ) : ℝ)| ≤ 5 * (d : ℝ) := by
      rw [Int.cast_natCast, abs_of_nonneg (by positivity), Nat.cast_mul, mul_comm]
      gcongr
      exact_mod_cast hk
    suffices h : ‖T a b (↑(d * k) : ℤ)‖ ≤ 5 * (1 + 5 * (d : ℝ)) / Real.sqrt q from
      h.trans (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
    rcases (by omega : a + b = 2 ∨ a + b = 1 ∨ a = 0 ∧ b = 0) with h | h | ⟨rfl, rfl⟩
    · exact (norm_quadratic_sumTrace ι hq a b _ h).trans (by gcongr)
    · exact (norm_sumTrace_single_legendre ι hq a b _ h).trans
        (div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
    have hi : (↑(d * k) : ℤ) ≠ 0 := by exact_mod_cast mul_ne_zero hd (by omega : k ≠ 0)
    have h := mixed_low_bound ι hq 0 0 _ (Or.inr (Or.inr hi)) (by omega)
    rw [rankBound_phase, Int.natAbs_natCast] at h
    rw [Int.cast_natCast, abs_of_nonneg (by positivity)] at ht
    exact h.trans (div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
  · rw [hr]
    simpa only [N, mul_one_div] using mul_le_mul_of_nonneg_left h₃ hN.le
  rw [hr]
  simpa only [N, mul_one_div] using mul_le_mul_of_nonneg_left h₅ hN.le

local notation "S" m:max n:max j:max => marginalSpectrum K ι m n j
local notation "A" m:max n:max j:max i:max => ι (combinationPowerTrace (M m n j) i)

/-- If the surviving roots lie inside the unit circle, the marginal tends
to zero over the tower of extensions. -/
theorem marginal_tendsto_zero (hq : q % 4 = 1) (m n : ℕ) (j : ℤ)
    (hs : ¬ ∃ z ∈ (S m n j).support, ‖z‖ = 1) :
    Tendsto (fun i ↦ A m n j i) atTop (𝓝 0) := by
  have ht : Tendsto (fun i : ℕ ↦ ∑ z ∈ (S m n j).support, ((S m n j) z : ℂ) * z ^ i)
      atTop (𝓝 (∑ _ ∈ (S m n j).support, (0 : ℂ))) := by
    refine tendsto_finsetSum _ fun z hz ↦ ?_
    have h := (marginalSpectrum_support ι hq m n j hz).2.lt_of_ne (fun h ↦ hs ⟨z, hz, h⟩)
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one h).const_mul ((S m n j) z : ℂ)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [← marginalSpectrum_powers, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
    one_mul, Finset.sum_const_zero, norm_zero] using ht.norm

private lemma no_unit (hq : q % 4 = 1) (m n : ℕ) (j : ℤ)
    (h : ∀ᶠ i in atTop, ‖A m n j i‖ ≤ 99 / 100) :
    ¬ ∃ z ∈ (S m n j).support, ‖z‖ = 1 := by
  rintro ⟨z, hz, hn⟩
  let g (i : ℕ) := max (‖A m n j i‖ ^ 2) ((99 / 100 : ℝ) ^ 2)
  have ht : Tendsto g atTop (𝓝 ((99 / 100 : ℝ) ^ 2)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h] with i hi
    exact (max_eq_right (pow_le_pow_left₀ (norm_nonneg _) hi 2)).symm
  have h₁ := le_of_tendsto_of_tendsto (marginalSpectrum_mean_square ι hq m n j)
    ht.cesaro (Eventually.of_forall fun N ↦
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ ↦ le_max_left _ _) (by positivity))
  have ha : (1 : ℝ) ≤ |((S m n j) z : ℝ)| := by
    exact_mod_cast Int.one_le_abs (Finsupp.mem_support_iff.mp hz)
  have h₂ : 1 ≤ ((S m n j) z : ℝ) ^ 2 := by nlinarith [sq_abs ((S m n j) z : ℝ)]
  have h₃ := h₂.trans ((Finset.single_le_sum (f := fun w ↦ ((S m n j) w : ℝ) ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_filter.mpr ⟨hz, hn⟩)).trans h₁)
  norm_num at h₃

private lemma norm_extension (m n : ℕ) (j : ℤ)
    {i : ℕ} [Fact (ringChar (L i) ≠ 2)] (hi : i ≠ 0) :
    ‖A m n j i‖ = ‖sumTrace ι (marginalTerms (L i) ι m n j) 1‖ := by
  simp only [combinationPowerTrace_extension ι hi, norm_mul, norm_pow, norm_neg,
    norm_one, one_pow, one_mul]

private lemma cubic_no_unit_pos (hq : q % 4 = 1) (m n : ℕ) (hm : m + n = 3) (hn : n ≤ m)
    (k : ℤ) (hk : 0 < k) : ¬ ∃ z ∈ (S m n k).support, ‖z‖ = 1 := by
  let s : Set ℤ := {j | ∃ z ∈ (S m n j).support, ‖z‖ = 1}
  have hs : s.Finite := by
    by_contra hi
    obtain ⟨t, ht, he⟩ := Set.Infinite.exists_subset_card_eq hi (((m + 1) * (n + 1)) ^ 2 + 1)
    have h := card_unit_phases_le ι hq m n t (fun _ hj ↦ ht hj)
    omega
  intro h
  obtain ⟨j, hj, hmax⟩ := hs.toFinset.exists_max_image id ⟨k, hs.mem_toFinset.mpr h⟩
  have hj' : 0 < j := hk.trans_le (hmax k (hs.mem_toFinset.mpr h))
  obtain ⟨d, rfl⟩ := Int.eq_ofNat_of_zero_le hj'.le
  have hb (b : ℕ) (h : 1 < b) : ∀ᶠ i in atTop, ‖A m n (↑(d * b) : ℤ) i‖ ≤ 1 / 10000 := by
    have hne : (↑(d * b) : ℤ) ∉ s := by
      intro hh
      have h₁ : (↑(d * b) : ℤ) ≤ d := hmax _ (hs.mem_toFinset.mpr hh)
      have h₂ : d < d * b := by simpa using Nat.mul_lt_mul_of_pos_left h (by omega : 0 < d)
      omega
    exact (tendsto_zero_iff_norm_tendsto_zero.mp
      (marginal_tendsto_zero ι hq m n _ hne)).eventually_le_const (by norm_num)
  have ht : Tendsto (fun i : ℕ ↦ Real.sqrt ((q : ℝ) ^ i)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt
      (by exact_mod_cast Fintype.one_lt_card (α := K)))
  refine no_unit ι hq m n d ?_ (hs.mem_toFinset.mp hj)
  filter_upwards [hb 3 (by decide), hb 5 (by decide), eventually_gt_atTop 0,
    ht.eventually (eventually_ge_atTop (50000 * (1 + 5 * (d : ℝ))))] with i h₃ h₅ hi hq'
  have he := extension_card hq hi.ne'
  have : Fact (ringChar (L i) ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four he⟩
  rw [norm_extension ι m n _ hi.ne'] at h₃ h₅ ⊢
  exact cubic_push ι he m n d hm hn (by omega)
    (by rw [ext_card hi.ne', Nat.cast_pow]; exact hq') h₃ h₅

/-- For cubic tests and every nonzero phase no weight-zero root survives.
The mean over extension fields decays, with no uniform rate asserted here. -/
theorem cubic_spectrum_lt_one (hq : q % 4 = 1) (m n : ℕ) (j : ℤ)
    (hm : m + n = 3) (hj : j ≠ 0) {z : ℂ} (hz : z ∈ (S m n j).support) :
    ‖z‖ < 1 := by
  refine (marginalSpectrum_support ι hq m n j hz).2.lt_of_ne fun he ↦ ?_
  refine no_unit ι hq m n j ?_ ⟨z, hz, he⟩
  have ht (a b : ℕ) (hab : a + b = 3) (hba : b ≤ a) :
      ∀ᶠ i in atTop, ‖A a b (|j|) i‖ ≤ 99 / 100 :=
    (tendsto_zero_iff_norm_tendsto_zero.mp (marginal_tendsto_zero ι hq a b |j|
      (cubic_no_unit_pos ι hq a b hab hba _ (abs_pos.mpr hj)))).eventually_le_const (by norm_num)
  have hs : ∀ᶠ i in atTop, ‖A m n (|j|) i‖ ≤ 99 / 100 := by
    rcases le_total n m with h | h
    · exact ht m n hm h
    filter_upwards [ht n m (by omega) h, eventually_gt_atTop 0] with i hi hi'
    have hq' := extension_card hq hi'.ne'
    have : Fact (ringChar (L i) ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hq'⟩
    rw [norm_extension ι _ _ _ hi'.ne'] at hi ⊢
    rwa [sumTrace_marginalTerms_comm ι hq']
  rcases le_total 0 j with h | h
  · rwa [abs_of_nonneg h] at hs
  filter_upwards [hs, eventually_gt_atTop 0] with i hi hi'
  have hq' := extension_card hq hi'.ne'
  have : Fact (ringChar (L i) ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hq'⟩
  rw [norm_extension ι _ _ _ hi'.ne'] at hi ⊢
  rwa [abs_of_nonpos h, sumTrace_marginalTerms_neg ι hq'] at hi

/-- The signed cubic identity traces decay on extension towers for every
nonzero phase, including the two mixed cubic tests. -/
theorem cubic_marginal_tendsto_zero (hq : q % 4 = 1) (m n : ℕ) (j : ℤ)
    (hm : m + n = 3) (hj : j ≠ 0) :
    Tendsto (fun i ↦ A m n j i) atTop (𝓝 0) := by
  apply marginal_tendsto_zero ι hq
  rintro ⟨z, hz, he⟩
  exact (cubic_spectrum_lt_one ι hq m n j hm hj hz).ne he

end Cubic

section MovingParameter

variable [DecidableEq K]

omit [Fact (ringChar K ≠ 2)] in
private lemma chiStep_scale (a : Kˣ) (f : K → ℂ) (x : K) :
    chiStep f (a.val * x) = chiStep (fun y ↦ f (a.val * y)) x := by
  unfold chiStep
  refine Fintype.sum_equiv (Equiv.mulLeft₀ a.val a.ne_zero).symm _ _ fun y ↦ ?_
  obtain ⟨t, rfl⟩ := (Equiv.mulLeft₀ a.val a.ne_zero).surjective y
  rw [Equiv.symm_apply_apply]
  change (quadraticChar K (a.val * t) : ℂ) * f (a.val * t) *
    (quadraticChar K (a.val * x - a.val * t) : ℂ) = _
  rw [← mul_sub, map_mul, map_mul, Int.cast_mul, Int.cast_mul]
  have h : (quadraticChar K a.val : ℂ) ^ 2 = 1 := by
    rw [← Int.cast_pow, quadraticChar_sq_one a.ne_zero, Int.cast_one]
  linear_combination (quadraticChar K t : ℂ) * f (a.val * t) * (quadraticChar K (x - t) : ℂ) * h

/-- At a variable output `a`, the twist *before* the two steps has a
moving singularity at `a`. This is where iteration would need a family
of transforms instead of the fixed transform for the quadratic band. -/
theorem conv_legendre_eq_chiStep (hq : q % 4 = 1) (f : Kˣ → ℂ) (a : Kˣ) :
    conv (trace ι (Kernel.extend (legendreKernel K 2 ι))) f a =
      (q : ℂ)⁻¹ * chiStep (chiStep (fun y : K ↦
        (quadraticChar K y : ℂ) ^ 3 * (quadraticChar K (a.val - y) : ℂ) * extendUnits f y))
        a.val := by
  let g (y : Kˣ) := f (a * y)
  have h : conv (trace ι (Kernel.extend (legendreKernel K 2 ι))) f a =
      ∑ y : Kˣ, trace ι (Kernel.extend (legendreKernel K 2 ι)) y * g y := by
    refine Fintype.sum_equiv (Equiv.inv _) _ _ fun y ↦ ?_
    rw [Equiv.inv_apply, trace_legendreKernel_inv ι hq]
  let H (y : K) := (quadraticChar K y : ℂ) ^ 3 *
    (quadraticChar K (a.val - y) : ℂ) * extendUnits f y
  have he (y : K) : H (a.val * y) =
      (quadraticChar K y : ℂ) ^ (0 + 3) * (quadraticChar K (1 - y) : ℂ) * extendUnits g y := by
    have he' : extendUnits f (a.val * y) = extendUnits g y := by
      by_cases hy : y = 0
      · simp [extendUnits, hy]
      simp only [extendUnits, dite_eq_right hy, dite_eq_right (mul_ne_zero a.ne_zero hy)]
      exact congrArg f (Units.ext rfl)
    have h₁ : (quadraticChar K a.val : ℂ) ^ 2 = 1 := by
      rw [← Int.cast_pow, quadraticChar_sq_one a.ne_zero, Int.cast_one]
    unfold H
    rw [he', show a.val - a.val * y = a.val * (1 - y) by ring, map_mul, map_mul,
      Int.cast_mul, Int.cast_mul, mul_pow, pow_succ, h₁, one_mul, Nat.zero_add]
    linear_combination (quadraticChar K y : ℂ) ^ 3 * (quadraticChar K (1 - y) : ℂ) *
      extendUnits g y * h₁
  change _ = _ * chiStep (chiStep H) a.val
  have h₂ : chiStep (chiStep H) a.val = chiStep (chiStep (fun y ↦ H (a.val * y))) 1 := by
    simpa only [mul_one, chiStep_scale a H] using chiStep_scale a (chiStep H) 1
  rw [h, h₂]
  simp_rw [he]
  rw [← sum_cubicSum_mul_eq_chiStep hq, Finset.mul_sum,
    ← sum_units_eq (fun x : K ↦ (q : ℂ)⁻¹ * ((quadraticChar K x : ℂ) ^ (0 + 2) *
      (quadraticChar K (1 - x) : ℂ) * cubicSum x * extendUnits g x)) (by simp)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hu : (quadraticChar K x.val : ℂ) ^ 2 = 1 := by
    rw [← Int.cast_pow, quadraticChar_sq_one x.ne_zero, Int.cast_one]
  have hc : cubicSum (R := ℂ) x.val = cubic x.val := by
    simp [cubicSum, cubic, MulChar.ringHomComp_apply]
  have hg : extendUnits g x.val = g x := by simp [extendUnits, x.ne_zero]
  rw [trace_legendreKernel, hc, hg, Nat.zero_add, hu, one_mul]
  simp only [MulChar.ringHomComp_apply, eq_intCast]
  ring

end MovingParameter

section High

local notation "S" m:max n:max j:max => marginalSpectrum K ι m n j

/-- The weight bound for surviving roots is equivalent to an exponential
bound along the extension tower. The constant here may depend on the base
field and the test. Taking `r = 1 / √q` isolates the geometric part of the rate. -/
theorem marginalSpectrum_radius_iff (m n : ℕ) (j : ℤ) {r : ℝ} (hr : 0 < r) :
    (∀ z ∈ (S m n j).support, ‖z‖ ≤ r) ↔
      ∃ B : ℝ, ∀ i : ℕ, i ≠ 0 → ‖ι (combinationPowerTrace (M m n j) i)‖ ≤ B * r ^ i := by
  classical
  let c := S m n j
  have h (i : ℕ) : ‖ι (combinationPowerTrace (M m n j) i)‖ =
      ‖∑ z ∈ c.support, (c z : ℂ) * z ^ i‖ := by
    unfold c
    rw [← marginalSpectrum_powers, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  constructor
  · intro hs
    refine ⟨∑ z ∈ c.support, ‖(c z : ℂ)‖, fun i _ ↦ ?_⟩
    rw [h, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z hz ↦ ?_)
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) (hs z hz) i)
      (norm_nonneg _)
  rintro ⟨B, hB⟩ z hz
  let f (x : ℂ) := x / (r : ℂ)
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have he (x : ℂ) : f x * (r : ℂ) = x := div_mul_cancel₀ x hr'
  have hi : Function.Injective f := Function.LeftInverse.injective
    (show Function.LeftInverse (fun y ↦ y * (r : ℂ)) f from he)
  suffices hu : ‖f z‖ ≤ 1 by
    rwa [show f z = z / (r : ℂ) from rfl, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr, div_le_iff₀ hr, one_mul] at hu
  refine root_bound (c.support.image f) (fun y ↦ (c (y * (r : ℂ)) : ℂ)) B ?_ (f z)
    (Finset.mem_image_of_mem _ hz) ?_
  · intro i
    rw [Finset.sum_image hi.injOn]
    simp_rw [he]
    unfold f
    simp_rw [div_pow, ← mul_div_assoc, ← Finset.sum_div]
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, ← h,
      div_le_iff₀ (by positivity)]
    exact hB _ (Nat.succ_ne_zero i)
  rw [he]
  exact Int.cast_ne_zero.mpr (Finsupp.mem_support_iff.mp hz)

/-- For a fixed field and a fixed cubic test with nonzero phase, decay is
exponential in the extension degree. The argument gives no uniform radius. -/
theorem cubic_marginal_exponential (hq : q % 4 = 1) (m n : ℕ) (j : ℤ)
    (hm : m + n = 3) (hj : j ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      ∃ B : ℝ, ∀ i : ℕ, i ≠ 0 → ‖ι (combinationPowerTrace (M m n j) i)‖ ≤ B * r ^ i := by
  classical
  let s := insert (0 : ℂ) (S m n j).support
  obtain ⟨z, hz, hmax⟩ := s.exists_max_image norm (Finset.insert_nonempty _ _)
  have he : ‖z‖ < 1 := by
    rcases Finset.mem_insert.mp hz with rfl | hz
    · norm_num
    exact cubic_spectrum_lt_one ι hq m n j hm hj hz
  obtain ⟨r, hr, hr'⟩ := exists_between he
  have hp := (norm_nonneg z).trans_lt hr
  refine ⟨r, hp, hr', (marginalSpectrum_radius_iff ι m n j hp).mp ?_⟩
  exact fun w hw ↦ (hmax w (Finset.mem_insert_of_mem hw)).trans hr.le

/-- The cost beyond signed mass. A positive multiplicity costs nothing
if its eigenvalue has weight at most minus one. -/
def spectralExcess (p : ℕ) (c : ℂ →₀ ℤ) : ℝ :=
  ∑ z ∈ c.support, max 0 (Real.sqrt p * ‖z‖ * |(c z : ℝ)| - (c z : ℝ))

/-- With the weight bound, only the total negative multiplicity needs control. -/
theorem spectralExcess_le_of_weights (p : ℕ) (c : ℂ →₀ ℤ)
    (hw : ∀ z ∈ c.support, Real.sqrt p * ‖z‖ ≤ 1) :
    spectralExcess p c ≤ 2 * ∑ z ∈ c.support, max 0 (-(c z : ℝ)) := by
  rw [spectralExcess, Finset.mul_sum]
  refine Finset.sum_le_sum fun z hz ↦ max_le (by positivity) ?_
  have h := mul_le_of_le_one_left (abs_nonneg (c z : ℝ)) (hw z hz)
  rcases le_total 0 (c z : ℝ) with ha | ha
  · rw [abs_of_nonneg ha] at h ⊢
    linarith [le_max_left (0 : ℝ) (-(c z : ℝ))]
  rw [abs_of_nonpos ha] at h ⊢
  linarith [le_max_right (0 : ℝ) (-(c z : ℝ))]

/-- The Euler calculation pays for the signed rank exactly. The only losses
are surviving negative multiplicities and positive roots above weight minus one. -/
theorem norm_marginal_le_of_spectrum (m n : ℕ) (j : ℤ) :
    ‖sumTrace ι (M m n j) 1‖ ≤
      ((rankBound m n j : ℝ) - D m n + spectralExcess q (S m n j)) / Real.sqrt q := by
  have h := marginalSpectrum_powers ι (K := K) m n j 1
  rw [map_combinationPowerTrace] at h
  have ht := norm_sum_le (S m n j).support (fun z ↦ ((S m n j) z : ℂ) * z ^ (1 : ℕ))
  rw [← h, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] at ht
  have he : ∑ z ∈ (S m n j).support, ((S m n j) z : ℝ) =
      (rankBound m n j : ℝ) - D m n := by
    exact_mod_cast marginalSpectrum_mass ι (K := K) m n j
  rw [le_div_iff₀' (by positivity), ← he, spectralExcess, ← Finset.sum_add_distrib]
  refine (mul_le_mul_of_nonneg_left ht (Real.sqrt_nonneg _)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ ↦ ?_
  rw [pow_one, norm_mul, Complex.norm_intCast, mul_comm |(↑((S m n j) z) : ℝ)|, ← mul_assoc]
  exact sub_le_iff_le_add'.mp (le_max_right _ _)

variable {C : ℝ}

/-- A sufficient geometric input on the signed stalk in degrees at least
three. The bound tolerates both lower-weight corrections and cancellations
across degrees. It does not require a middle subquotient or a trace identity. -/
theorem remainingMixedHigh_of_spectralExcess
    (h : ∀ m n : ℕ, ∀ j : ℤ, n ≤ m → 0 ≤ j → 3 ≤ m + n →
      24 * (1 + (1 + C)) * marginalCost m n j < Real.sqrt q →
      spectralExcess q (S m n j) ≤ C * marginalCost m n j * D m n) :
    RemainingMixedHigh K ι (1 + C) := by
  refine ⟨fun m n j hnm hj hm hs ↦ ⟨MiddleWithError.ofNormLe ι ?_⟩⟩
  refine (norm_marginal_le_of_spectrum ι m n j).trans
    (div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  have hr : (rankBound m n j : ℝ) ≤ D m n * marginalCost m n j := by
    refine (rankBound_le m n j).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    unfold marginalCost
    linarith [show 0 ≤ (m : ℝ) * (m + 2) by positivity,
      show 0 ≤ (n : ℝ) * (n + 2) by positivity]
  linarith only [hr, h m n j hnm hj hm hs, show 0 ≤ D m n by positivity]

/-- The remaining input to the marginal involves only total Legendre degree
at least three. The quadratic estimate no longer enters as a hypothesis. -/
theorem mellin_marginal_of_high_only (hC : 0 ≤ C)
    (h : ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (hq : Fintype.card F % 4 = 1),
      letI : Fact (ringChar F ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hq⟩
      ∃ e : E →+* ℂ, RemainingMixedHigh F e C) :
    Mellin.MellinMarginalStmt := by
  refine mellin_marginal_of_high (C := C + 4) (by linarith) fun F _ _ _ hq ↦ ?_
  let : Fact (ringChar F ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hq⟩
  obtain ⟨e, H⟩ := h F hq
  refine ⟨e, ⟨fun m n j hn hj hm hs ↦ ?_⟩, ⟨fun c d hc hd ↦ ?_⟩⟩
  · have hp : 0 ≤ marginalCost m n j := by unfold marginalCost; positivity
    obtain ⟨P⟩ := H.mixed m n j hn hj hm (lt_of_le_of_lt (by gcongr; linarith) hs)
    exact ⟨P.mono e (by nlinarith)⟩
  exact ((quadraticBand_unconditional e hq).pairing c d hc hd).trans (by gcongr; linarith)

/-- The same high-degree input gives the joint polynomial law. -/
theorem pure_mellin_law_of_high_only (hC : 0 ≤ C)
    (h : ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (hq : Fintype.card F % 4 = 1),
      letI : Fact (ringChar F ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hq⟩
      ∃ e : PadicAlgCl 2 →+* ℂ, RemainingMixedHigh F e C) :
    ∀ (f : MvPolynomial (Fin 3) ℂ), ∃ C : ℝ, 0 < C ∧
      ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K]
        (hq : Fintype.card K % 4 = 1),
        let _ : Fintype (MulChar K ℂ) := Fintype.ofFinite _
        let _ : DecidableEq (MulChar K ℂ) := Classical.decEq _
        let adm : Finset (MulChar K ℂ) := Finset.univ.filter (fun η ↦ η ^ 4 ≠ 1)
        adm.Nonempty →
        let χℂ : MulChar K ℂ := (quadraticChar K).ringHomComp (Int.castRingHom ℂ)
        ‖(adm.card : ℂ)⁻¹ *
          (∑ η ∈ adm,
            MvPolynomial.eval
              ![mellinAdjEig K hq η, mellinSignedSum K hq η,
                mellinSignedSum K hq (η * χℂ)] f) -
          ∫ x in (-1 : ℝ)..1,
            ((1 / (Real.pi * Real.sqrt (1 - x ^ 2)) : ℝ) : ℂ) *
              ∫ y in (-2 : ℝ)..2,
                ((Real.sqrt (4 - y ^ 2) / (2 * Real.pi) : ℝ) : ℂ) *
                  ∫ z in (-2 : ℝ)..2,
                    ((Real.sqrt (4 - z ^ 2) / (2 * Real.pi) : ℝ) : ℂ) *
                      MvPolynomial.eval ![(x : ℂ), (y : ℂ), (z : ℂ)] f‖ ≤
          C / Real.sqrt (Fintype.card K : ℝ) :=
  Mellin.pure_mellin_law_of_marginal (mellin_marginal_of_high_only hC h)

end High

end Paley.Arithmetic.MellinMultConv
