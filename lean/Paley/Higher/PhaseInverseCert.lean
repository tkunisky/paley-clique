/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Paley.Higher.MomentsAndThinning
public import Paley.Tree.BernsteinPositivity

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The scalar inverse comparison in Lemma 21.2 (`lem:inverse`)

We count walks by their last step, convolve the resulting moment sequences as in
`code/four-class/phase_inverse/phase.py`, and verify the degree-fifteen Bernstein certificate.
Provides both a finite/linear-functional form and a `MeasureTheory.Measure` probability-law form
(including the signed resolvent bound under absolute-moment domination).
-/

public section

namespace Paley.Higher

open Finset Paley.Tree

/-- Counts at each endpoint in nonnegative Dynkin coordinates.
The six steps come in opposite pairs. -/
@[expose] def su3Walks : ℕ → ℕ → ℕ → ℕ
  | 0, a, b => if a + b = 0 then 1 else 0
  | n + 1, a, b =>
    let w := su3Walks n
    w (a + 1) b + w a (b + 1) +
      (match a with
       | 0 => 0
       | i + 1 => w i b + w i (b + 1)) +
      (match b with
       | 0 => 0
       | j + 1 => w a j + w (a + 1) j)

/-- Counts at each endpoint in partition coordinates. The diagonal blocks two steps
and the horizontal axis blocks the step to a negative second coordinate. -/
@[expose] def usp4Walks : ℕ → ℕ → ℕ → ℕ
  | 0, a, b => if a + b = 0 then 1 else 0
  | n + 1, a, b =>
    let w := usp4Walks n
    if a < b then 0 else
      w (a + 1) b +
        (match a with
         | 0 => 0
         | i + 1 => if b ≤ i then w i b + w (i + 1) (b + 1) else 0) +
        (match b with
         | 0 => 0
         | j + 1 => w a j)

/-- Returns to the origin for the unitary trace plus its conjugate. -/
@[expose] def su3WalkCount (n : ℕ) : ℕ := su3Walks n 0 0

/-- Returns to the origin for the symplectic trace. -/
@[expose] def usp4WalkCount (n : ℕ) : ℕ := usp4Walks n 0 0

/-- Return counts in increasing order of the length, before taking convolutions. -/
theorem phaseWalkCount_values :
    (List.range 16).map su3WalkCount =
      [1, 0, 2, 2, 12, 30, 130, 462, 1946, 7980, 34776, 153120, 694056, 3194334,
        14971242, 71133062] ∧
    (List.range 16).map usp4WalkCount =
      [1, 0, 1, 0, 3, 0, 14, 0, 84, 0, 594, 0, 4719, 0, 40898, 0] := by
  decide +kernel

/-- Semicircle moments are Catalan numbers in even degrees and zero in odd degrees. -/
@[expose] def semicircleMomentNat (n : ℕ) : ℕ :=
  if n % 2 = 0 then n.choose (n / 2) / (n / 2 + 1) else 0

/-- Binomial convolution for the moments of a sum of independent variables. -/
@[expose] def phaseConvolution (f g : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ j ∈ range (n + 1), n.choose j * f j * g (n - j)

/-- Moments of the maximizing law. Multiplying the variable by twenty gives the
sum of five times the first triple of traces and one copy of the second triple. -/
@[expose] def phaseMaxMoment (n : ℕ) : ℚ :=
  let triple := fun f => phaseConvolution (phaseConvolution f f) su3WalkCount
  let first := fun j => 5 ^ j * triple semicircleMomentNat j
  (phaseConvolution first (triple usp4WalkCount) n : ℚ) / 20 ^ n

set_option maxHeartbeats 2000000 in
-- Kernel-checked Weyl-chamber walk convolution through degree 15.
/-- Exact moments from the walk recurrences through degree fifteen. -/
theorem phaseMaxMoment_values :
    phaseMaxMoment 0 = 1 ∧
    phaseMaxMoment 1 = 0 ∧
    phaseMaxMoment 2 = 13 / 50 ∧
    phaseMaxMoment 3 = 63 / 2000 ∧
    phaseMaxMoment 4 = 15599 / 80000 ∧
    phaseMaxMoment 5 = 11541 / 160000 ∧
    phaseMaxMoment 6 = 3811367 / 16000000 ∧
    phaseMaxMoment 7 = 52543953 / 320000000 ∧
    phaseMaxMoment 8 = 5137955823 / 12800000000 ∧
    phaseMaxMoment 9 = 26057849391 / 64000000000 ∧
    phaseMaxMoment 10 = 1094579291643 / 1280000000000 ∧
    phaseMaxMoment 11 = 1419094467153 / 1280000000000 ∧
    phaseMaxMoment 12 = 4448638540166007 / 2048000000000000 ∧
    phaseMaxMoment 13 = 67490520047980029 / 20480000000000000 ∧
    phaseMaxMoment 14 = 103331603863269067 / 16384000000000000 ∧
    phaseMaxMoment 15 = 86828924117380197753 / 8192000000000000000 := by
  decide +kernel

/-- The support radius of the maximizing variable. -/
@[expose] noncomputable def phaseRadius : ℝ := 16 / 5

/-- Squared inner node of the symmetric comparison law. -/
@[expose] noncomputable def phaseA : ℝ := 2177 / 10000

/-- Variance of the comparison law. -/
@[expose] noncomputable def phaseV : ℝ := 2608 / 10000

/-- Truncation after clearing the quadratic factor, for any sequence of moments. -/
@[expose] noncomputable def inverseTruncation (m : ℕ → ℝ) (b x : ℝ) : ℝ :=
  m 2 + m 3 * x + ∑ i ∈ Icc 4 15, (m i - b ^ 2 * m (i - 2)) * x ^ (i - 2)

/-- The polynomial `B` of Lemma 20.2. -/
@[expose] noncomputable def phasePolyB (x : ℝ) : ℝ :=
  inverseTruncation (fun i => phaseMaxMoment i) phaseRadius x

/-- Clear the denominator of the four-point rule to compare it with `B`. -/
@[expose] noncomputable def phaseResidual (x : ℝ) : ℝ :=
  phaseV - phaseRadius ^ 2 * phaseA * x ^ 2 - (1 - phaseA * x ^ 2) * phasePolyB x

private theorem expand_Icc (f : ℕ → ℝ) :
    ∑ i ∈ Icc 4 15, f i = ∑ i ∈ range 12, f (4 + i) := by
  rw [show Icc 4 15 = Ico 4 16 by decide, sum_Ico_eq_sum_range]

/-- Common positive scale for the Bernstein coefficients. -/
@[expose] def phaseScale : ℕ := 139407522674024886207077626675200000

/-- Integer controls for the residual after substituting `x = u / b` and clearing
the least common denominator of the sixteen Bernstein coefficients. -/
@[expose] def phaseCtrl (k : ℕ) : Matrix (Fin 1) (Fin 1) ℤ :=
  Matrix.of fun _ _ => match k with
    | 0 => 111526018139219908965662101340160
    | 1 => 20039831384391077392267408834560
    | 2 => -33227728573290287086485777678336
    | 3 => -45870961338573526559895242932224
    | 4 => -14294629156655013749549816610816
    | 5 => 66357972357191431810597383045120
    | 6 => 202319876829230804839175081164800
    | 7 => 401365488834414360080265957605376
    | 8 => 673038590178922194158208243728384
    | 9 => 1028963839266278002050720319143936
    | 10 => 1483274661071546708584266486251520
    | 11 => 2053211938057117205766613204205568
    | 12 => 2759989036050295886157836974424064
    | 13 => 3630107402541592736711896129978368
    | 14 => 4697505248444788937478915539609664
    | 15 => 6007325841875516871899602293642765
    | _ => 0

set_option maxHeartbeats 3000000 in
-- Kernel-checked degree-15 Bernstein subdivision (6 terminal intervals, depth 6).
/-- The midpoint verifier accepts the integer controls with depth budget six. -/
theorem phaseCtrl_verified : verifyBernstein 15 6 phaseCtrl = true := by
  decide +kernel

set_option maxHeartbeats 3000000 in
-- Kernel-checked verification of the 6 terminal intervals in the adaptive tree.
/-- The five failed control tests and six successful ones in the adaptive subdivision.
The terminal intervals have endpoints 0, 1/8, 5/32, 3/16, 1/4, 1/2 and 1. -/
theorem phaseCtrl_subdivision :
    let l := splitLeft 15 phaseCtrl
    let ll := splitLeft 15 l
    let llr := splitRight 15 ll
    let llrl := splitLeft 15 llr
    [phaseCtrl, l, ll, llr, llrl].map (checkControls 15) =
      [false, false, false, false, false] ∧
    [splitLeft 15 ll, splitLeft 15 llrl, splitRight 15 llrl, splitRight 15 llr,
      splitRight 15 l, splitRight 15 phaseCtrl].map (checkControls 15) =
      [true, true, true, true, true, true] := by
  decide +kernel

set_option maxHeartbeats 3000000 in
-- Degree-15 polynomial expansion and rational normalization across all 16 Bernstein controls.
/-- The scaled controls represent the residual identically, including both endpoints. -/
theorem phaseResidual_eq_intBernstein (u : ℝ) :
    (phaseScale : ℝ) * phaseResidual (u / phaseRadius) =
      intBernstein 15 phaseCtrl u 0 0 := by
  simp only [phaseResidual, phasePolyB, inverseTruncation, expand_Icc,
    intBernstein, bernsteinEval, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.map_apply, bernsteinBasis]
  norm_num [sum_range_succ, phaseMaxMoment_values, phaseRadius, phaseA, phaseV,
    phaseScale, phaseCtrl, Nat.choose]
  ring

private theorem phaseRadius_pos : 0 < phaseRadius := by norm_num [phaseRadius]

private theorem phaseA_lt_v : phaseA < phaseV := by norm_num [phaseA, phaseV]

private theorem phaseV_lt_sq : phaseV < phaseRadius ^ 2 := by
  norm_num [phaseV, phaseRadius]

/-- Strict positivity holds on the closed interval, even at the support boundary. -/
theorem phaseResidual_pos {x : ℝ} (hx : x ∈ Set.Icc 0 (1 / phaseRadius)) :
    0 < phaseResidual x := by
  have hb := phaseRadius_pos
  have hu := mul_nonneg hx.left hb.le
  have hu' := (le_div_iff₀ hb).mp hx.right
  have hs : ∀ k ≤ 15, (phaseCtrl k).IsSymm := fun _ _ => Matrix.IsSymm.ext fun _ _ => rfl
  have hp := (verifyBernstein_sound phaseCtrl hs phaseCtrl_verified hu hu').diag_pos (i := 0)
  rw [← phaseResidual_eq_intBernstein, mul_div_cancel_right₀ x hb.ne'] at hp
  exact pos_of_mul_pos_right hp (by norm_num [phaseScale])

/-- Polynomial comparison with the quotient for the four-point rule. -/
theorem phasePolyB_lt_fourPoint {x : ℝ} (hx : x ∈ Set.Icc 0 (1 / phaseRadius)) :
    phasePolyB x <
      (phaseV - phaseRadius ^ 2 * phaseA * x ^ 2) / (1 - phaseA * x ^ 2) := by
  have hb := phaseRadius_pos
  have hu := (le_div_iff₀ hb).mp hx.right
  have hsq : phaseRadius ^ 2 * x ^ 2 ≤ 1 := by
    rw [mul_comm, ← mul_pow]
    exact pow_le_one₀ (mul_nonneg hx.left hb.le) hu
  have hd : 0 < 1 - phaseA * x ^ 2 := by
    unfold phaseA phaseRadius at *
    linarith only [hsq]
  rw [lt_div_iff₀ hd, mul_comm]
  exact sub_pos.mp (phaseResidual_pos hx)

section Truncation

/-- Exact finite expansion. The term of degree sixteen carries the entire tail. -/
theorem inverse_series_truncation_eq {t x b : ℝ} (h : 1 - x * t ≠ 0) :
    (1 - b ^ 2 * x ^ 2) * ((1 - x * t)⁻¹ - 1 - x * t) =
      x ^ 2 * inverseTruncation (fun i => t ^ i) b x -
        x ^ 16 * t ^ 14 * (b ^ 2 - t ^ 2) / (1 - x * t) := by
  rw [inverseTruncation, expand_Icc]
  norm_num [sum_range_succ]
  field_simp
  ring

/-- Pointwise upper bound on the support. The discarded term has the same sign
for positive and negative values of the variable. -/
theorem inverse_series_truncation_le {t x b : ℝ} (hb : 0 < b) (ht : |t| ≤ b)
    (hx : 0 ≤ x) (hxb : x < 1 / b) :
    (1 - b ^ 2 * x ^ 2) * ((1 - x * t)⁻¹ - 1 - x * t) ≤
      x ^ 2 * inverseTruncation (fun i => t ^ i) b x := by
  have hd : 0 < 1 - x * t :=
    sub_pos.mpr ((mul_le_mul_of_nonneg_left ((le_abs_self t).trans ht) hx).trans_lt
      ((lt_div_iff₀ hb).mp hxb))
  have hs : 0 ≤ b ^ 2 - t ^ 2 := sub_nonneg.mpr (sq_le_sq.mpr (ht.trans (le_abs_self b)))
  rw [inverse_series_truncation_eq hd.ne']
  exact sub_le_self _ (div_nonneg (by positivity) hd.le)

private theorem inverseTruncation_regroup (m : ℕ → ℝ) (b x : ℝ) :
    inverseTruncation m b x =
      (1 - b ^ 2 * x ^ 2) * (∑ j ∈ range 12, m (2 + j) * x ^ j) +
        m 14 * x ^ 12 + m 15 * x ^ 13 := by
  rw [inverseTruncation, expand_Icc]
  norm_num [sum_range_succ]
  ring

/-- Regroup by moment before applying upper bounds. Only the first twelve terms
carry the factor `1 - b² x²`, which is nonnegative throughout the interval. -/
theorem inverseTruncation_mono {f g : ℕ → ℝ} {b x : ℝ}
    (hm : ∀ i ∈ Icc 2 15, f i ≤ g i) (hx : 0 ≤ x) (hd : 0 ≤ 1 - b ^ 2 * x ^ 2) :
    inverseTruncation f b x ≤ inverseTruncation g b x := by
  rw [inverseTruncation_regroup, inverseTruncation_regroup]
  refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left (sum_le_sum ?_) hd)
    (mul_le_mul_of_nonneg_right (hm 14 (by decide)) (by positivity)))
    (mul_le_mul_of_nonneg_right (hm 15 (by decide)) (by positivity))
  intro j hj
  have hj' := mem_range.mp hj
  exact mul_le_mul_of_nonneg_right (hm (2 + j) (mem_Icc.mpr (by omega))) (by positivity)

private theorem phase_factor_pos {x : ℝ} (hx : |x| < 1 / phaseRadius) :
    0 < 1 - phaseRadius ^ 2 * x ^ 2 := by
  have hb := phaseRadius_pos
  rw [sub_pos, mul_comm, ← sq_abs x, ← mul_pow]
  exact pow_lt_one₀ (by positivity) ((lt_div_iff₀ hb).mp hx) (by decide)

variable {Ω : Type*} (E : (Ω → ℝ) →ₗ[ℝ] ℝ) (t : Ω → ℝ)

private theorem map_inverseTruncation (b x : ℝ) :
    E (fun ω => inverseTruncation (fun i => t ω ^ i) b x) =
      inverseTruncation (fun i => E (fun ω => t ω ^ i)) b x := by
  let p := fun i : ℕ => fun ω => t ω ^ i
  have he : (fun ω => inverseTruncation (fun i => t ω ^ i) b x) =
      p 2 + x • p 3 + ∑ i ∈ Icc 4 15, x ^ (i - 2) • (p i - b ^ 2 • p (i - 2)) := by
    ext ω
    simp only [inverseTruncation, p, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
      Finset.sum_apply, smul_eq_mul, mul_comm]
  rw [he]
  simp only [p, map_add, map_smul, map_sum, map_sub, smul_eq_mul, inverseTruncation, mul_comm]

/-- The cleared resolvent bound for a normalized positive linear functional.
It suffices to majorize the moments of orders two through fifteen. -/
theorem kmax_resolvent_le_phasePolyB (hE : Monotone E) (hone : E 1 = 1) (hzero : E t = 0)
    (ht : ∀ ω, |t ω| ≤ phaseRadius)
    (hm : ∀ i ∈ Icc 2 15, E (fun ω => t ω ^ i) ≤ (phaseMaxMoment i : ℝ))
    {x : ℝ} (hx : 0 ≤ x) (hxb : x < 1 / phaseRadius) :
    (1 - phaseRadius ^ 2 * x ^ 2) * (E (fun ω => (1 - x * t ω)⁻¹) - 1) ≤
      x ^ 2 * phasePolyB x := by
  have hd := phase_factor_pos (x := x) (by rwa [abs_of_nonneg hx])
  have hp : (1 - phaseRadius ^ 2 * x ^ 2) •
      ((fun ω => (1 - x * t ω)⁻¹) - (1 : Ω → ℝ) - x • t) ≤
      x ^ 2 • (fun ω => inverseTruncation (fun i => t ω ^ i) phaseRadius x) :=
    fun ω => inverse_series_truncation_le phaseRadius_pos (ht ω) hx hxb
  have he := hE hp
  simp only [map_smul, map_sub, smul_eq_mul, hone, hzero, mul_zero, sub_zero,
    map_inverseTruncation] at he
  exact he.trans (mul_le_mul_of_nonneg_left (inverseTruncation_mono hm hx hd.le) (sq_nonneg x))

/-- Scalar inverse comparison evaluated at `|x|` for a normalized positive linear functional
(note that one-sided moment upper bounds control `(1 - |x| t)⁻¹`, not `(1 - x t)⁻¹` at `x < 0`;
for the signed resolvent at arbitrary `x` under absolute-moment bounds, see
`kmax_resolvent_signed_le_fourPoint_measure`). The right side is the average at the two pairs of
opposite nodes, with their respective masses. -/
theorem kmax_resolvent_le_fourPoint (hE : Monotone E) (hone : E 1 = 1) (hzero : E t = 0)
    (ht : ∀ ω, |t ω| ≤ phaseRadius)
    (hm : ∀ i ∈ Icc 2 15, E (fun ω => t ω ^ i) ≤ (phaseMaxMoment i : ℝ))
    {x : ℝ} (hx : |x| < 1 / phaseRadius) :
    E (fun ω => (1 - |x| * t ω)⁻¹) ≤ fourPointExpectation phaseA phaseV phaseRadius x := by
  have h := kmax_resolvent_le_phasePolyB E t hE hone hzero ht hm (abs_nonneg x) hx
  have hB := phasePolyB_lt_fourPoint (x := |x|) ⟨abs_nonneg x, hx.le⟩
  rw [sq_abs] at h hB
  rw [← sub_le_sub_iff_right (1 : ℝ), ← mul_le_mul_iff_right₀ (phase_factor_pos hx),
    fourPoint_moment_rule_mul phaseA_lt_v phaseV_lt_sq hx]
  exact h.trans (mul_le_mul_of_nonneg_left hB.le (sq_nonneg x))

section MeasureExpectation

open MeasureTheory

private lemma integrable_pow_of_ae_abs_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {t : Ω → ℝ}
    (ht_meas : AEMeasurable t μ) (ht : ∀ᵐ ω ∂μ, |t ω| ≤ phaseRadius) (i : ℕ) :
    Integrable (fun ω => t ω ^ i) μ := by
  refine Integrable.of_bound (ht_meas.pow_const i).aestronglyMeasurable (phaseRadius ^ i) ?_
  filter_upwards [ht] with ω hω
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) hω i

private lemma integrable_resolvent_of_ae_abs_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {t : Ω → ℝ}
    (ht_meas : AEMeasurable t μ) (ht : ∀ᵐ ω ∂μ, |t ω| ≤ phaseRadius)
    {x : ℝ} (hx : 0 ≤ x) (hxb : x < 1 / phaseRadius) :
    Integrable (fun ω => (1 - x * t ω)⁻¹) μ := by
  have hb : 0 < phaseRadius := phaseRadius_pos
  have hden_pos : 0 < 1 - x * phaseRadius := by
    have : x * phaseRadius < 1 := (lt_div_iff₀ hb).mp hxb
    linarith
  have hmeas : AEMeasurable (fun ω => (1 - x * t ω)⁻¹) μ :=
    (aemeasurable_const.sub (aemeasurable_const.mul ht_meas)).inv
  refine Integrable.of_bound hmeas.aestronglyMeasurable (1 - x * phaseRadius)⁻¹ ?_
  filter_upwards [ht] with ω hω
  have hle : 1 - x * phaseRadius ≤ 1 - x * t ω := by
    have : x * t ω ≤ x * phaseRadius :=
      mul_le_mul_of_nonneg_left ((le_abs_self (t ω)).trans hω) hx
    linarith
  have hpos : 0 < 1 - x * t ω := lt_of_lt_of_le hden_pos hle
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)]
  exact inv_anti₀ hden_pos hle

private lemma integrable_finset_sum_aux {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω => ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun ω => ∑ i ∈ insert a s, f i ω) = fun ω => f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_aux {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun ω => ∑ i ∈ insert a s, f i ω) = fun ω => f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [hfun, integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_aux s fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

private lemma integral_inverseTruncation {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {t : Ω → ℝ}
    (ht_meas : AEMeasurable t μ) (ht : ∀ᵐ ω ∂μ, |t ω| ≤ phaseRadius) (b x : ℝ) :
    ∫ ω, inverseTruncation (fun i => t ω ^ i) b x ∂μ =
      inverseTruncation (fun i => ∫ ω, t ω ^ i ∂μ) b x := by
  have hint : ∀ i : ℕ, Integrable (fun ω => t ω ^ i) μ :=
    fun i => integrable_pow_of_ae_abs_le ht_meas ht i
  have hterm : ∀ i ∈ Icc 4 15,
      Integrable (fun ω => (t ω ^ i - b ^ 2 * t ω ^ (i - 2)) * x ^ (i - 2)) μ :=
    fun i _ => ((hint i).sub ((hint (i - 2)).const_mul _)).mul_const _
  have h23 : Integrable (fun ω => t ω ^ 2 + t ω ^ 3 * x) μ :=
    (hint 2).add ((hint 3).mul_const x)
  have hsum : Integrable
      (fun ω => ∑ i ∈ Icc 4 15, (t ω ^ i - b ^ 2 * t ω ^ (i - 2)) * x ^ (i - 2)) μ :=
    integrable_finset_sum_aux _ hterm
  simp only [inverseTruncation]
  rw [integral_add h23 hsum, integral_add (hint 2) ((hint 3).mul_const x), integral_mul_const,
    integral_finset_sum_aux _ hterm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_mul_const, integral_sub (hint i) ((hint (i - 2)).const_mul _),
    integral_const_mul]

/-- Cleared resolvent bound for any probability measure `μ` supported on
`[-phaseRadius, phaseRadius]` with mean zero and moments bounded above by `phaseMaxMoment`.
This applies directly to continuous laws (such as the Haar and semicircle laws in `lem:inverse`). -/
theorem kmax_resolvent_le_phasePolyB_measure {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (t : Ω → ℝ)
    (ht_meas : AEMeasurable t μ) (ht : ∀ᵐ ω ∂μ, |t ω| ≤ phaseRadius)
    (hzero : ∫ ω, t ω ∂μ = 0)
    (hm : ∀ i ∈ Icc 2 15, ∫ ω, t ω ^ i ∂μ ≤ (phaseMaxMoment i : ℝ))
    {x : ℝ} (hx : 0 ≤ x) (hxb : x < 1 / phaseRadius) :
    (1 - phaseRadius ^ 2 * x ^ 2) * ((∫ ω, (1 - x * t ω)⁻¹ ∂μ) - 1) ≤
      x ^ 2 * phasePolyB x := by
  have hd := phase_factor_pos (x := x) (by rwa [abs_of_nonneg hx])
  have hint_res := integrable_resolvent_of_ae_abs_le ht_meas ht hx hxb
  have hint_pow : ∀ i : ℕ, Integrable (fun ω => t ω ^ i) μ :=
    fun i => integrable_pow_of_ae_abs_le ht_meas ht i
  have hint_t : Integrable t μ := by simpa using hint_pow 1
  have hint_lhs : Integrable
      (fun ω => (1 - phaseRadius ^ 2 * x ^ 2) * ((1 - x * t ω)⁻¹ - 1 - x * t ω)) μ :=
    ((hint_res.sub (integrable_const 1)).sub (hint_t.const_mul x)).const_mul _
  have hint_trunc : Integrable
      (fun ω => inverseTruncation (fun i => t ω ^ i) phaseRadius x) μ := by
    simp only [inverseTruncation]
    refine ((hint_pow 2).add ((hint_pow 3).mul_const x)).add
      (integrable_finset_sum_aux _ fun i _ =>
        ((hint_pow i).sub ((hint_pow (i - 2)).const_mul _)).mul_const _)
  have hle_ae : ∀ᵐ ω ∂μ,
      (1 - phaseRadius ^ 2 * x ^ 2) * ((1 - x * t ω)⁻¹ - 1 - x * t ω) ≤
        x ^ 2 * inverseTruncation (fun i => t ω ^ i) phaseRadius x := by
    filter_upwards [ht] with ω hω
    exact inverse_series_truncation_le phaseRadius_pos hω hx hxb
  have hint_le := integral_mono_ae hint_lhs (hint_trunc.const_mul (x ^ 2)) hle_ae
  have hsub1 : ∫ ω, ((1 - x * t ω)⁻¹ - 1 - x * t ω) ∂μ =
      (∫ ω, ((1 - x * t ω)⁻¹ - 1) ∂μ) - ∫ ω, x * t ω ∂μ :=
    integral_sub (hint_res.sub (integrable_const (1 : ℝ))) (hint_t.const_mul x)
  have hsub2 : ∫ ω, ((1 - x * t ω)⁻¹ - 1) ∂μ =
      (∫ ω, (1 - x * t ω)⁻¹ ∂μ) - ∫ _ : Ω, (1 : ℝ) ∂μ :=
    integral_sub hint_res (integrable_const (1 : ℝ))
  rw [integral_const_mul, hsub1, hsub2, integral_const_mul, hzero, mul_zero, sub_zero,
    integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_inverseTruncation ht_meas ht phaseRadius x] at hint_le
  exact hint_le.trans
    (mul_le_mul_of_nonneg_left (inverseTruncation_mono hm hx hd.le) (sq_nonneg x))

/-- Probability-measure scalar inverse comparison evaluated at `|x|` under one-sided moment
upper bounds. -/
theorem kmax_resolvent_le_fourPoint_measure {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (t : Ω → ℝ)
    (ht_meas : AEMeasurable t μ) (ht : ∀ᵐ ω ∂μ, |t ω| ≤ phaseRadius)
    (hzero : ∫ ω, t ω ∂μ = 0)
    (hm : ∀ i ∈ Icc 2 15, ∫ ω, t ω ^ i ∂μ ≤ (phaseMaxMoment i : ℝ))
    {x : ℝ} (hx : |x| < 1 / phaseRadius) :
    ∫ ω, (1 - |x| * t ω)⁻¹ ∂μ ≤ fourPointExpectation phaseA phaseV phaseRadius x := by
  have h := kmax_resolvent_le_phasePolyB_measure μ t ht_meas ht hzero hm (abs_nonneg x) hx
  have hB := phasePolyB_lt_fourPoint (x := |x|) ⟨abs_nonneg x, hx.le⟩
  rw [sq_abs] at h hB
  rw [← sub_le_sub_iff_right (1 : ℝ), ← mul_le_mul_iff_right₀ (phase_factor_pos hx),
    fourPoint_moment_rule_mul phaseA_lt_v phaseV_lt_sq hx]
  exact h.trans (mul_le_mul_of_nonneg_left hB.le (sq_nonneg x))

/-- Signed probability-measure scalar inverse comparison (`lem:inverse`, `paper.tex` L2641–L2680):
under absolute-moment domination `|∫ t^i ∂μ| ≤ phaseMaxMoment i` for `2 ≤ i ≤ 15`,
`∫ (1 - x t)⁻¹ ∂μ ≤ fourPointExpectation phaseA phaseV phaseRadius x` holds at BOTH signs of `x`
with `|x| < 1 / phaseRadius`. -/
theorem kmax_resolvent_signed_le_fourPoint_measure {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (t : Ω → ℝ)
    (ht_meas : AEMeasurable t μ) (ht : ∀ᵐ ω ∂μ, |t ω| ≤ phaseRadius)
    (hzero : ∫ ω, t ω ∂μ = 0)
    (hm : ∀ i ∈ Icc 2 15, |∫ ω, t ω ^ i ∂μ| ≤ (phaseMaxMoment i : ℝ))
    {x : ℝ} (hx : |x| < 1 / phaseRadius) :
    ∫ ω, (1 - x * t ω)⁻¹ ∂μ ≤ fourPointExpectation phaseA phaseV phaseRadius x := by
  by_cases hxp : 0 ≤ x
  · have habs : |x| = x := abs_of_nonneg hxp
    simpa only [habs] using kmax_resolvent_le_fourPoint_measure μ t ht_meas ht hzero
      (fun i hi => (le_abs_self _).trans (hm i hi)) hx
  · have hxn : x < 0 := lt_of_not_ge hxp
    have habs : |x| = -x := abs_of_neg hxn
    have ht'_meas : AEMeasurable (fun ω => -t ω) μ := ht_meas.neg
    have ht' : ∀ᵐ ω ∂μ, |-t ω| ≤ phaseRadius := by
      filter_upwards [ht] with ω hω
      simpa [abs_neg] using hω
    have hzero' : ∫ ω, -t ω ∂μ = 0 := by rw [integral_neg, hzero, neg_zero]
    have hm' : ∀ i ∈ Icc 2 15, ∫ ω, (-t ω) ^ i ∂μ ≤ (phaseMaxMoment i : ℝ) := by
      intro i hi
      have hpow : (fun ω => (-t ω) ^ i) = fun ω => (-1 : ℝ) ^ i * t ω ^ i := by
        ext ω; rw [neg_eq_neg_one_mul, mul_pow]
      rw [hpow, integral_const_mul]
      calc (-1 : ℝ) ^ i * ∫ ω, t ω ^ i ∂μ
          ≤ |(-1 : ℝ) ^ i * ∫ ω, t ω ^ i ∂μ| := le_abs_self _
        _ = |∫ ω, t ω ^ i ∂μ| := by rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        _ ≤ (phaseMaxMoment i : ℝ) := hm i hi
    have hbound := kmax_resolvent_le_fourPoint_measure μ (fun ω => -t ω) ht'_meas ht' hzero' hm' hx
    simpa [habs] using hbound

end MeasureExpectation

end Truncation

end Paley.Higher
