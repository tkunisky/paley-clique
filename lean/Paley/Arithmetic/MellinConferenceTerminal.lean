/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceHigherRank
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
import WeilConjectures.WeilSheaf.BaseChangeField.Stalk
import WeilConjectures.WeilSheaf.BaseChangeField.Comparison
import WeilConjectures.WeilSheaf.FrobeniusTwistSubobject
import WeilConjectures.WeilSheaf.GeometricConstituentMono
import WeilConjectures.WeilSheaf.LisseFiltration
import WeilConjectures.WeilSheaf.CondensedModelWeil
import all Paley.Arithmetic.MellinConferenceGerms
import all Paley.Arithmetic.MellinConferenceSplitting
import all Paley.Arithmetic.MellinMixedMiddle
import all Paley.Arithmetic.MellinUniformRankBounds
import all Paley.Arithmetic.MellinRawCurvePerversity
import all Paley.Arithmetic.MellinMultConv
import all Paley.Arithmetic.LegendreIrreducibility
import WeilConjectures.DeligneLaumon.Reduction.QuasiFiniteMixed
import WeilConjectures.DeligneLaumon.AffineLine.CurvePunctualPart
import WeilConjectures.DeligneLaumon.Reduction.MixedLisseOpen
import Mathlib.Tactic

/-!
The terminal rank gives square-root cancellation against the original seed.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinByConference.Curve.Convolution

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

open Limits LegendreSymPower MellinSheaf
local notation "T" => gmScheme K
local notation "π₀" => T ↘ pt
attribute [local instance 1100] CategoryTheory.instOverClass

variable {ι : E →+* ℂ}

open Splitting

local notation "q" => Fintype.card K
variable {D : LisseOnDenseOpen K 2}

open Recurrence Filter Topology Scheme.Hom Extension TameCurveBound

variable {u : Eˣ}

local notation "Q" => (Nat.card K : ℝ)
local notation "ρ" => (Q ^ ((1 : ℝ) / 2))
open scoped ComplexConjugate

variable {G : LisseOnDenseOpen K 2}

namespace Vertex

local notation "V" => Vertex K ι
variable (hq : Fintype.card K % 4 = 1)

open MellinBlocks
open AppendixAAdmissible AppendixACofactor AppendixAPermTransport StabilizerStripping

local notation "δ" => Real.sqrt (q : ℝ)
local notation "A₁" => algebraMap K (L 1)

def sample (ι : E →+* ℂ) (D : W) (t : K) : ℝ := (ι (values D 1 (A₁ t))).re
def vector (x : V) (t : Kˣ) := sample ι x.rep t.val

/-- A nonnegative measure of size that works even while undoing preparations. -/
def weight (x : V) : ℝ := x.size + x.z + x.i + x.p + x.fixedAt 1

theorem weight_eq (x : V) : x.weight = x.size + (x.cost : ℝ) := by
  unfold weight cost off mass defect
  push_cast
  ring

theorem weight_formula (x : V) :
    x.weight = rk x.rep + (lineRank x.rep 0 : ℝ) + infRank x.rep +
      middleRank x.rep + lineRank x.rep 1 := by
  simp [weight, size, z, fixedAt, i, p]

theorem rank_le_weight (x : V) : (rk x.rep : ℝ) ≤ x.weight := by
  rw [weight_formula]
  linarith [Nat.cast_nonneg (α := ℝ) (lineRank x.rep 0),
    Nat.cast_nonneg (α := ℝ) (lineRank x.rep 1), Nat.cast_nonneg (α := ℝ) (infRank x.rep),
    Nat.cast_nonneg (α := ℝ) (middleRank x.rep)]

theorem weight_pos (x : V) : 0 < x.weight :=
  lt_of_lt_of_le (by exact_mod_cast rank_positive _ x.pure.simple) x.rank_le_weight

omit [Fact (ringChar K ≠ 2)] in
theorem delta_one (K : Type) [Field K] [Fintype K] : 1 ≤ Real.sqrt (Fintype.card K : ℝ) :=
  Real.one_le_sqrt.mpr (by exact_mod_cast Fintype.card_pos)

omit [Fintype K] in
theorem norm_value [Finite K] {D : LisseOnDenseOpen K 2} (hd : SimplePure ι D) (n : ℕ)
    (t : galoisExtension K n) : ‖ι (values D n t)‖ ≤ rk D := by
  simpa using value_estimate hd.pure n t

omit [Fintype K] in
theorem norm_far [Finite K] {D : LisseOnDenseOpen K 2} (hd : SimplePure ι D) (n : ℕ) :
    ‖ι (tr (atInfinity D) n)‖ ≤ rk D := by
  rw [← invert_zero]
  simpa only [rk_invert] using norm_value hd.inv n 0

theorem abs_sample (hd : SimplePure ι D) (t : K) : |sample ι D t| ≤ rk D :=
  (Complex.abs_re_le_norm _).trans (norm_value hd _ _)

theorem abs_vector (x : V) (t : Kˣ) : |x.vector t| ≤ x.weight :=
  (abs_sample x.pure _).trans x.rank_le_weight

theorem sum_sample (hd : SimplePure ι D) (h : Many D) :
    |∑ t, sample ι D t| ≤ (middleRank D : ℝ) * δ + rk D := by
  have e : ∑ t : K, values D 1 (A₁ t) = ∑ t, values D 1 t :=
    Fintype.sum_equiv (degreeOneEquiv K).toEquiv _ _ fun _ ↦ rfl
  have hm : ‖ι (tr (middle D) 1)‖ ≤ (middleRank D : ℝ) * δ := by
    simpa only [tr, middleRank, pow_one, ← Real.sqrt_eq_rpow, Nat.card_eq_fintype_card]
      using hd.pure_middle.hasWeightsAtMost.norm_map_trace_frobeniusEnd_pow_le 1
  unfold sample
  rw [← Complex.re_sum _ (fun t ↦ ι (values D 1 (A₁ t))), ← map_sum, e,
    eq_sub_of_add_eq (h.sum one_ne_zero), map_sub, map_neg]
  refine (Complex.abs_re_le_norm _).trans ((norm_sub_le _ _).trans ?_)
  rw [norm_neg]
  exact add_le_add hm (norm_far hd 1)

variable [DecidableEq K]

def signs (l : List K) (t : K) := (l.map fun a ↦ chi ℝ (t - a)).prod

omit [Fact (ringChar K ≠ 2)] in
theorem abs_chi (t : K) : |chi ℝ t| ≤ 1 := by
  by_cases h : t = 0
  · simp [h]
  have := chi_sq (R := ℝ) h
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

omit [Fact (ringChar K ≠ 2)] in
theorem abs_signs (l : List K) (t : K) : |signs l t| ≤ 1 := by
  induction l with
  | nil => simp [signs]
  | cons a l ih =>
    change |chi ℝ (t - a) * signs l t| ≤ 1
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_chi _)).trans ih

theorem sample_twist (a t : K) (ht : t ≠ a) :
    sample ι (twistAt a D) t = chi ℝ (t - a) * sample ι D t := by
  rw [sample, sample, values_twistAt _ _ one_ne_zero ((A₁).injective.ne ht), ← map_sub,
    chi_base one_ne_zero Fact.out, pow_one, map_mul]
  simp [chi]

theorem add_root (a : K) (l : List K) (D : W) (ι : E →+* ℂ) :
    (∑ t, signs l t * sample ι (twistAt a D) t) =
      ∑ t, signs (a :: l) t * sample ι D t + signs l a * sample ι (twistAt a D) a := by
  rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib, Finset.sum_eq_single a]
  · simp [signs]
  · intro t _ ht
    rw [sample_twist _ _ ht]
    simp only [signs, List.map_cons, List.prod_cons]
    ring
  simp

theorem weighted (hd : SimplePure ι D) (h : Many D) (l : List K) :
    |∑ t, signs l t * sample ι D t| ≤
      ((middleRank D : ℝ) + infRank D + (2 * l.length + 1) * rk D) * δ := by
  induction l generalizing D with
  | nil =>
    simp only [signs, List.map_nil, List.prod_nil, one_mul, List.length_nil, Nat.cast_zero,
      mul_zero, zero_add]
    refine (sum_sample hd h).trans ?_
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (infRank D)) (Real.sqrt_nonneg (q : ℝ)),
      mul_le_mul_of_nonneg_left (delta_one K) (Nat.cast_nonneg (α := ℝ) (rk D))]
  | cons a l ih =>
    have he := h.euler a
    have hl : (middleRank (twistAt a D) : ℝ) + infRank (twistAt a D) ≤
        middleRank D + (infRank D : ℝ) + rk D := by
      have hh : lineRank D a ≤ rk D := rk_le _ _
      exact_mod_cast (by omega : middleRank (twistAt a D) + infRank (twistAt a D) ≤
        middleRank D + infRank D + rk D)
    have h₁ := ih (hd.atRoot a) (h.mask a)
    rw [rk_twistAt] at h₁
    have h₂ : |signs l a * sample ι (twistAt a D) a| ≤ rk D := by
      rw [abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) (abs_signs l a)).trans ?_
      simpa only [rk_twistAt] using abs_sample (hd.atRoot a) a
    rw [eq_sub_of_add_eq (add_root a l D ι).symm]
    refine (abs_sub _ _).trans ((add_le_add h₁ h₂).trans ?_)
    rw [List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith [mul_le_mul_of_nonneg_right hl (Real.sqrt_nonneg (q : ℝ)),
      mul_le_mul_of_nonneg_left (delta_one K) (Nat.cast_nonneg (α := ℝ) (rk D))]

omit [Fact (ringChar K ≠ 2)] in
theorem nonzero_sum (f : K → ℝ) : ∑ t : Kˣ, f t = ∑ t, f t - f 0 := by
  rw [units_sum, ← Finset.sum_erase_add _ _ (Finset.mem_univ 0), add_sub_cancel_right]

theorem terminal (x : V) (h : 2 ≤ x.size) (a c d : K) :
    |∑ t : Kˣ, signs [a, c, d] t * x.vector t| ≤ 8 * x.weight * δ := by
  have hm : Many x.rep := ⟨x.pure.simple, by unfold size at h; omega⟩
  have ht := weighted x.pure hm [a, c, d]
  have hz : |signs [a, c, d] 0 * sample ι x.rep 0| ≤ rk x.rep := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_signs _ _)).trans (abs_sample x.pure _)
  unfold vector
  rw [nonzero_sum (fun t ↦ signs [a, c, d] t * sample ι x.rep t)]
  refine (abs_sub _ _).trans ((add_le_add ht hz).trans ?_)
  rw [weight_formula]
  norm_num
  have hu := delta_one K
  have hv := Real.sqrt_nonneg (q : ℝ)
  linarith [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) (rk x.rep)),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) (middleRank x.rep)) hv,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) (infRank x.rep)) hv,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) (lineRank x.rep 0)) hv,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) (lineRank x.rep 1)) hv]

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
