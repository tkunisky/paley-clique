/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferencePowerNorm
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
import WeilConjectures.EtaleCohomology.Purity.RealSheaves.BoundaryStalkInvariantsUnconditional
import WeilConjectures.RepresentationTheory.WeilGroupBoundedExtension
import WeilConjectures.WeilSheaf.RealPurity
import Mathlib.Tactic

/-!
Quadratic congruences with a common 2-adic normalization

Compare two trace sums whose local traces agree at all even powers.
Every closed point still contributing at degree 2^m k has degree
divisible by 2^m. This remains true after dividing the two sums by the
same exponential factor.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinByConference.Curve

open AlgebraicGeometry CategoryTheory WeilSheaf FiniteField
open QuadraticKummer NecklaceMC NecklaceSealing FourierGeom MellinMultConv
open NecklaceTwistedOrigin MellinModTwoEuler

noncomputable section

variable {K : Type} [Field K] [Finite K] [Fact (ringChar K ≠ 2)]
attribute [local instance] extensionFintype extensionDecidableEq

local notation "E" => PadicAlgCl 2
local notation "L" n:max => galoisExtension K n
local notation "W" => LisseOnDenseOpen K 2
local notation "pt" => Spec (CommRingCat.of K)
local notation "Y" => affineLine K
local notation "i∞" => ProjectiveLine.infinityChart pt

open IsUltrametricDist TameCurveBound

/-- The valuation ring in the coefficient field. -/
def ball : Subring E where
  carrier := {x | ‖x‖ ≤ 1}
  zero_mem' := by simp
  one_mem' := by simp
  neg_mem' := by
    intro x hx
    simpa using (show ‖x‖ ≤ 1 from hx)
  add_mem' := fun {x y} hx hy ↦ (norm_add_le_max x y).trans (max_le hx hy)
  mul_mem' := by
    intro x y hx hy
    change ‖x * y‖ ≤ 1
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hy).trans hx

theorem two_norm : ‖(2 : E)‖ < 1 := by
  rw [← Nat.cast_ofNat (R := E) (n := 2), ← map_natCast (algebraMap (Padic 2) E),
    norm_algebraMap']
  exact Padic.norm_p_lt_one

/-- A sum of exponentials all of whose bases have integral inverse. -/
def Recurrent (f : ℕ → E) : Prop :=
  ∃ s : Multiset (E × E), (∀ b ∈ s, b.2 ≠ 0 ∧ b.2⁻¹ ∈ ball) ∧
    ∀ n, f n = (s.map fun b ↦ b.1 * b.2 ^ n).sum

theorem Recurrent.add {f g : ℕ → E} (h : Recurrent f) (h' : Recurrent g) :
    Recurrent (fun n ↦ f n + g n) := Series.add h h'

theorem Recurrent.sub {f g : ℕ → E} (h : Recurrent f) (h' : Recurrent g) :
    Recurrent (fun n ↦ f n - g n) := Series.sub h h'

theorem Recurrent.eq_zero {f : ℕ → E} (h : Recurrent f)
    (hc : ∀ m k : ℕ, k ≠ 0 → ((2 : E) ^ m)⁻¹ * f (2 ^ m * k) ∈ ball) :
    f 0 = 0 := by
  have hf : Series ball f := h
  have hle (m : ℕ) : ‖f 0‖ ≤ ‖(2 : E)‖ ^ m := by
    have he := ((hf.dilate (2 ^ m)).scale (((2 : E) ^ m)⁻¹)).at_zero ball.toAddSubgroup
      (fun _ ha _ hb ↦ ball.mul_mem ha hb) (hc m)
    change ‖((2 : E) ^ m)⁻¹ * f (2 ^ m * 0)‖ ≤ 1 at he
    rw [mul_zero, norm_mul, norm_inv, norm_pow,
      inv_mul_le_iff₀ (pow_pos (norm_pos_iff.mpr two_ne_zero) _), mul_one] at he
    exact he
  by_contra hn
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.mpr hn) two_norm
  exact hm.not_ge (hle m)

theorem Radius.recurrent {M : FrobeniusModule.{1} E} {u : Eˣ} (h : Radius M ‖(u : E)‖) :
    Recurrent fun n ↦ (u : E)⁻¹ ^ n * tr M n := by
  let s := (rootsOf M).map ((u : E)⁻¹ * ·)
  refine ⟨s.map fun x ↦ (1, x), ?_, fun n ↦ ?_⟩
  · intro p hp
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hp
    have hne : x ≠ 0 := fun hz ↦ scaled_ne_zero (inv_ne_zero u.ne_zero)
      (roots_nonzero M) (hz ▸ hx)
    refine ⟨hne, ?_⟩
    change ‖x⁻¹‖ ≤ 1
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
    rw [norm_inv, norm_mul, norm_inv, h _ (NecklaceTwistedOrigin.eigen hy),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr u.ne_zero), inv_one]
  simp only [Multiset.map_map, Function.comp_def, one_mul]
  exact ((psum_mul (rootsOf M) (u : E)⁻¹ n).trans
    (congrArg _ (psum_roots M n))).symm

section Congruences

variable {X : Scheme} [X.Over (Spec (.of K))]

local notation "π₀" => (X ↘ pt)

theorem Slope.scaled {u : Eˣ} {F : WeilSheaf K 2 X} (h : Slope F ‖(u : E)‖)
    (n : ℕ) (y : (π₀).fieldPoints (L n)) :
    (u : E)⁻¹ ^ n * F.traceFunction n y ∈ ball := by
  change ‖_‖ ≤ (1 : ℝ)
  rw [norm_mul, norm_pow, norm_inv, inv_pow,
    inv_mul_le_iff₀ (pow_pos (norm_pos_iff.mpr u.ne_zero) _), mul_one]
  exact h.trace_bound (norm_nonneg _) n y

variable [LocallyOfFiniteType (X ↘ Spec (.of K))] [IsSeparated (X ↘ Spec (.of K))]
  [QuasiCompact (X ↘ Spec (.of K))]

theorem trace_congruent {F G : WeilSheaf K 2 X} {u : Eˣ}
    (hf : Slope F ‖(u : E)‖) (hg : Slope G ‖(u : E)‖)
    (he : ∀ n : ℕ, n ≠ 0 → ∀ (y : (π₀).fieldPoints (L n)) (x : X.finitePoints),
      y.val.base (IsLocalRing.closedPoint _) = x.val →
      Even (n / (π₀).degreeOver x.val) → F.traceFunction n y = G.traceFunction n y)
    (m k : ℕ) (hk : k ≠ 0) :
    ((2 : E) ^ m)⁻¹ * ((u : E)⁻¹ ^ (2 ^ m * k) *
      (altTrace F (2 ^ m * k) - altTrace G (2 ^ m * k))) ∈ ball := by
  classical
  let n := 2 ^ m * k
  have hn : n ≠ 0 := by unfold n; positivity
  let T := ((π₀).finite_setOf_degreeOver_le n).toFinset
  have ht (x : X.finitePoints) (hx : (π₀).degreeOver x.val ∣ n) : x ∈ T :=
    (((π₀).finite_setOf_degreeOver_le n).mem_toFinset).mpr
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hx)
  rw [altTrace_pos _ hn, altTrace_pos _ hn, sum_traceFunction_eq_sum F hn ht,
    sum_traceFunction_eq_sum G hn ht, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
  apply Subring.sum_mem
  intro x hx
  have hd := (Finset.mem_filter.mp hx).2
  obtain ⟨y, hy⟩ := (π₀).exists_fieldPoints_base_eq_of_degreeOver_dvd hn x.property hd
  rw [← traceFunction_eq_trace_frobeniusEnd_stalk_pow F _ _ _ hy,
    ← traceFunction_eq_trace_frobeniusEnd_stalk_pow G _ _ _ hy, ← mul_sub,
    mul_left_comm ((u : E)⁻¹ ^ _), ← mul_assoc, mul_sub]
  rcases Nat.even_or_odd (n / (π₀).degreeOver x.val) with h | h
  · rw [he n hn y x hy h, sub_self, mul_zero]
    exact ball.zero_mem
  have hd' : 2 ^ m ∣ (π₀).degreeOver x.val := by
    apply ((Nat.coprime_two_left.mpr h).pow_left m).dvd_of_dvd_mul_right
    rw [Nat.mul_div_cancel' hd]
    exact dvd_mul_right _ _
  obtain ⟨d, hd'⟩ := hd'
  refine ball.mul_mem ?_ (ball.sub_mem (hf.scaled n y) (hg.scaled n y))
  rw [hd', Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, inv_mul_cancel_left₀ (by positivity)]
  exact natCast_mem ball d

end Congruences

end

end Paley.Arithmetic.MellinByConference.Curve
