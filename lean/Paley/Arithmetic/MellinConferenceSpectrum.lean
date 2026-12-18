/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceParabolic
import all Paley.Arithmetic.MellinPhaseAndMixed
import all Paley.Arithmetic.NecklaceLocalFourier
import all Paley.Arithmetic.NecklaceTwistedOrigin
import all Paley.Arithmetic.NecklaceKatzSealing
import all Paley.Arithmetic.MellinModTwoEuler
import all Paley.Arithmetic.FourierGeometricIrred
import WeilConjectures.WeilSheaf.ExtensionByZeroAdjunction
import WeilConjectures.WeilSheaf.StalkExtensionByZero
import all Paley.Arithmetic.MellinConferenceFourier
import all Paley.Arithmetic.MellinParityAndKatzMonodromy
import Mathlib.Tactic

/-!
Local eigenvalues of the conference transform

The parabolic part gives the eigenvalues of modulus one.
All smaller eigenvalues come from the input at the same point,
with the choice of quadratic character reversed.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinByConference.Curve

open AlgebraicGeometry CategoryTheory WeilSheaf FiniteField
open QuadraticKummer NecklaceMC NecklaceSealing FourierGeom MellinMultConv
open NecklaceTwistedOrigin MellinModTwoEuler

noncomputable section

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

open QuadraticGauss TameCurveBound

variable {D P : LisseOnDenseOpen K 2}

local notation "A" n:max => algebraMap K (galoisExtension K n)
local notation "b" => (halfTwist K 2 ι : E)

universe v

abbrev rootsOf (M : FrobeniusModule.{v} E) := M.frobeniusEnd.charpoly.roots

def psum (s : Multiset E) (n : ℕ) : E := (s.map (· ^ n)).sum

theorem psum_roots (M : FrobeniusModule.{v} E) (n : ℕ) :
    psum (rootsOf M) n = tr M n :=
  (LinearMap.trace_pow_eq_sum_pow_roots_charpoly _ _).symm

@[simp] theorem psum_add (s t : Multiset E) (n : ℕ) :
    psum (s + t) n = psum s n + psum t n := by simp [psum]

@[simp] theorem psum_mul (s : Multiset E) (a : E) (n : ℕ) :
    psum (s.map (a * ·)) n = a ^ n * psum s n := by
  simp [psum, mul_pow, Multiset.sum_map_mul_left]

@[simp] theorem psum_zero (s : Multiset E) : psum s 0 = s.card := by
  simp [psum]

theorem roots_nonzero (M : FrobeniusModule.{v} E) : 0 ∉ rootsOf M :=
  LinearMap.zero_notMem_roots_charpoly (LinearEquiv.isUnit_det' M.frobenius)

private theorem psum_series {s : Multiset E} (hs : 0 ∉ s) : Series ⊤ (psum s) := by
  refine ⟨s.map (fun x ↦ (1, x)), fun a ha ↦ ?_, fun n ↦ ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp ha
    exact ⟨fun h ↦ hs ((show x = 0 from h) ▸ hx), trivial⟩
  simp [psum]

theorem psum_ext {s t : Multiset E} (hs : 0 ∉ s) (ht : 0 ∉ t)
    (h : ∀ n, n ≠ 0 → psum s n = psum t n) : s = t := by
  apply power_sums
  intro n
  by_cases hn : n = 0
  · subst n
    exact (psum_series hs).eq_zero (psum_series ht) h
  exact h n hn

def lower (ι : E →+* ℂ) (s : Multiset E) := s.filter (fun x ↦ ‖ι x‖ < 1)

def upper (ι : E →+* ℂ) (s : Multiset E) := s.filter (fun x ↦ ¬ ‖ι x‖ < 1)

def low (ι : E →+* ℂ) (M : FrobeniusModule.{v} E) := psum (lower ι (rootsOf M))

theorem split (ι : E →+* ℂ) (s : Multiset E) : lower ι s + upper ι s = s :=
  Multiset.filter_add_not _ _

theorem lower_sum (ι : E →+* ℂ) (s t : Multiset E) :
    lower ι (s + t) = lower ι s + lower ι t := Multiset.filter_add _ _ _

theorem scaled_ne_zero {a : E} (ha : a ≠ 0) {s : Multiset E} (hs : 0 ∉ s) :
    0 ∉ s.map (a * ·) := by
  intro h
  obtain ⟨x, hx, he⟩ := Multiset.mem_map.mp h
  exact hs ((mul_eq_zero.mp he |>.resolve_left ha) ▸ hx)

omit [Fact (ringChar K ≠ 2)] in
theorem half_norm (K : Type) [Field K] [Fintype K] (ι : E →+* ℂ) :
    ‖ι (halfTwist K 2 ι : E)‖ = (Real.sqrt (Fintype.card K))⁻¹ := by
  rw [map_halfTwist, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]

omit [Fact (ringChar K ≠ 2)] in
theorem half_lt_one (K : Type) [Field K] [Fintype K] (ι : E →+* ℂ) :
    ‖ι (halfTwist K 2 ι : E)‖ < 1 := by
  rw [half_norm]
  exact inv_lt_one_of_one_lt₀ ((Real.lt_sqrt zero_le_one).mpr (by
    rw [one_pow]
    exact_mod_cast Fintype.one_lt_card))

/-- The trace formula with its two weight constraints. -/
structure LocalLaw (K : Type) [Field K] [Fintype K] (ι : E →+* ℂ)
    (X M Z : FrobeniusModule.{1} E) : Prop where
  eqn : ∀ n : ℕ, n ≠ 0 → tr X n = (halfTwist K 2 ι : E) ^ n * (tr M n + tr Z n)
  pure : M.IsPureOfWeight ι (Nat.card K) 1
  bound : ∀ x, Z.frobeniusEnd.HasEigenvalue x → ‖ι x‖ ≤ 1

namespace LocalLaw

variable {X M Z : FrobeniusModule.{1} E}

omit [Fact (ringChar K ≠ 2)] in
theorem roots (h : LocalLaw K ι X M Z) :
    rootsOf X = (rootsOf M).map (b * ·) + (rootsOf Z).map (b * ·) := by
  apply psum_ext (roots_nonzero _)
  · exact fun he ↦ (Multiset.mem_add.mp he).elim
      (scaled_ne_zero (Units.ne_zero _) (roots_nonzero _))
      (scaled_ne_zero (Units.ne_zero _) (roots_nonzero _))
  intro n hn
  rw [psum_add, psum_mul, psum_mul, psum_roots, psum_roots, psum_roots, ← mul_add]
  exact h.eqn n hn

omit [Fact (ringChar K ≠ 2)] in
theorem rank (h : LocalLaw K ι X M Z) :
    Module.finrank E X.carrier = Module.finrank E M.carrier + Module.finrank E Z.carrier := by
  rw [← NecklaceTwistedOrigin.roots_card X, ← NecklaceTwistedOrigin.roots_card M,
    ← NecklaceTwistedOrigin.roots_card Z]
  change (rootsOf X).card = _
  rw [h.roots, Multiset.card_add, Multiset.card_map, Multiset.card_map]

omit [Fact (ringChar K ≠ 2)] in
theorem smaller (h : LocalLaw K ι X M Z) :
    lower ι (rootsOf X) = (rootsOf Z).map (b * ·) := by
  have hm : lower ι ((rootsOf M).map (b * ·)) = 0 := by
    refine Multiset.filter_eq_nil.mpr fun a ha ↦ ?_
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp ha
    rw [map_mul, norm_mul, half_norm, h.pure _ (NecklaceTwistedOrigin.eigen hx),
      ← Real.sqrt_eq_rpow, Nat.card_eq_fintype_card, inv_mul_cancel₀ (by positivity)]
    exact lt_irrefl _
  rw [h.roots, lower_sum, hm, zero_add]
  refine Multiset.filter_eq_self.mpr fun a ha ↦ ?_
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp ha
  rw [map_mul, norm_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _)
    (h.bound _ (NecklaceTwistedOrigin.eigen hx))) (half_lt_one K ι)

omit [Fact (ringChar K ≠ 2)] in
theorem low_trace (h : LocalLaw K ι X M Z) (n : ℕ) :
    low ι X n = b ^ n * tr Z n := by
  rw [low, h.smaller, psum_mul, psum_roots]

omit [Fact (ringChar K ≠ 2)] in
theorem below_rank (h : LocalLaw K ι X M Z) :
    below ι 1 X = Module.finrank E Z.carrier := by
  change (lower ι (rootsOf X)).card = _
  rw [h.smaller, Multiset.card_map]
  exact NecklaceTwistedOrigin.roots_card _

end LocalLaw

abbrev stalkAt (D : W) (a : K) := D.directImage.stalk (linePoint a)

theorem SimplePure.stalk_bound (h : SimplePure ι D) (a : K) (x : E)
    (hx : (stalkAt D a).frobeniusEnd.HasEigenvalue x) : ‖ι x‖ ≤ 1 := by
  simpa using D.hasWeightsAtMost_directImage h.pure.hasWeightsAtMost (linePoint a) x hx

theorem Exact.at_finite (h : Exact ι D P) (hq : q % 4 = 1) (hd : SimplePure ι D)
    (ht : Two D) (a : K) :
    LocalLaw K ι (stalkAt P a) (middle (twistAt a D)) (stalkAt (twistAt a D) a) := by
  refine ⟨fun n hn ↦ ?_, (hd.atRoot a).pure_middle, (hd.atRoot a).stalk_bound a⟩
  simpa only [rational] using h.finite hq hd ht a hn

theorem Exact.at_infty (h : Exact ι D P) (h' : Exact ι P D)
    (hq : q % 4 = 1) (hd : SimplePure ι D) {a : K} (hx : Drop D a) :
    LocalLaw K ι (atInfinity P.kummerTwist) (middle D) (atInfinity D) := by
  refine ⟨fun n hn ↦ h.infinity h' hq hd hx hn, hd.pure_middle, fun x h' ↦ ?_⟩
  simpa using weight_infinity hd.pure x h'

end

end Paley.Arithmetic.MellinByConference.Curve
