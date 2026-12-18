/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.FreeProb.Row12ChebyshevBasisAndMarkedTwoReduction
import all Paley.FreeProb.Row12SignedPairCancellation
import all Paley.FreeProb.Row12SingleMarkPairCancellation
import all Paley.FreeProb.Row12GrowingShiftedMomentsBridge
import all Paley.Arithmetic.Row5SalieMaskedHyperbolaClosure
import Mathlib.Tactic

/-!
# The signed boundary diagonal and the cubic trace

The three choices of an anchor pair are equivalent under permutations of the chart.
For the first pair, write the two endpoints as x and ax.
The sign on this edge becomes χ(1-a), and its Legendre factor depends only on a.

Expand the two chart indicators at x and ax.
With no complement factors, the signed second moment of the Legendre family suffices.
With one factor, inversion gives a product of two conference entries.
With both factors, a fractional linear map handles the quartic sum.
The extra χ(x) gives a quintic sum.
The fibers of y + az/y, with y = ax, split it into two cubic sums.
A quadratic transformation separates a and the diagonal index z in their roots.
All the resulting parameter maps have fibers of size at most two.
This gives a second moment estimate for the diagonal without a pointwise estimate.

For the cubic trace we remove the unrestricted sum over the intermediate vertex.
The remaining correlation is given in `cubicResidual_sum`.
Its cancellation is a hypothesis in `PostWave62CCancellation`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.FreeProb.Row12SignedBoundaryCommutatorPush

open Paley.Spectral Paley.Quartet Matrix Filter Topology
open Row12CenteredCycleExpansionPush Row12GrowingShiftedMomentsBridge
open Row12SingleMarkPairCancellationPush (averageBound markMax)
open Row12SecondMomentPush Row12FromOpenWordBridge ChartToOpenPathComparison
open FiveFaceCliqueBridge TwoCopiesRowLimitBridge Row12TwoCopyOperatorBridge
open Row12SpectralTailAndAnchorBridge Row12IndependentMarkBridge Row12DistinctTripleRepair
open CliqueFrameArithmeticBridge QuartetFreeMoments Row10AndRow7OpenWordBridge
open Row12BothEdgesCancellationPush Row12ChebyshevBasisAndMarkedTwoReductionPush
open Polynomial AmalgamatedCentering

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

local notation "Q" => (Fintype.card K : ℝ)
local notation "L" => localX K
local notation "B" => opB0 K
local notation "J" => ChartToOpenPathComparison.chartOnes K
local notation "R" => Real.sqrt Q
local notation "T" => localSet K
open Finset Paley.Arithmetic.LegendreSymPower
open Row12SignedPairCancellationPush
open Paley.Arithmetic.Row5SalieMaskedHyperbolaClosurePush (twice conf confL2 rootTransfer)

def ch (x : K) : ℝ := quadraticChar K x

local notation "χ" => ch (K := K)
local notation "V" => legendreV K
local notation "S" => squares K

private lemma cmul (x y : K) : χ (x * y) = χ x * χ y := by simp [ch, map_mul]

private lemma csq {x : K} (h : x ≠ 0) : χ (x ^ 2) = 1 := by
  unfold ch
  exact_mod_cast quadraticChar_sq_one' h

private lemma cb (x : K) : |χ x| ≤ 1 := Row5FiniteFieldChart.abs_quadraticChar_le_one x

private lemma cn (hq : Fintype.card K % 4 = 1) (x : K) : χ (-x) = χ x := by
  simpa [ch] using congrArg (fun n : ℤ => (n : ℝ)) (Basic.quadraticChar_sub_comm hq 0 x)

/-- Two conference columns paired with a weight. -/
def block (w : K → ℝ) (a z : K) : ℝ :=
  ∑ t, w t * χ (t - a) * χ (t - z)

/-- Unnormalized cubic character sum with roots 0, a and z. -/
def ell (a z : K) : ℝ := block χ a z

private def Two {α : Type} (p : α → K) : Prop :=
  ∀ x y, p y = p x → y = x ∨ ∀ w, p w = p x → w ≠ x → w = y

section Energy

variable {α β : Type} [Fintype α] [Fintype β]

private def liftSum (p : α → K) (f : α → ℝ) (t : K) := ∑ x, χ (t - p x) * f x

private lemma liftEnergy (hq : Fintype.card K % 4 = 1) (p : α → K) (hp : Two p)
    (f : α → ℝ) :
    ∑ t, liftSum p f t ^ 2 ≤ 2 * Q * ∑ x, f x ^ 2 := by
  let v := liftSum p f
  have e : ∑ t, v t ^ 2 = ∑ x, conf v (p x) * f x := by
    simp only [sq, conf, sum_mul]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun t _ => ?_
    conv_lhs => lhs; unfold v liftSum
    rw [sum_mul]
    refine sum_congr rfl fun x _ => ?_
    unfold ch
    rw [Basic.quadraticChar_sub_comm hq t (p x)]
    ring
  have h := (twice p (conf v) hp).trans
    (mul_le_mul_of_nonneg_left (confL2 hq v) (by norm_num))
  have hs := (sum_mul_sq_le_sq_mul_sq univ (fun x => conf v (p x)) f).trans
    (mul_le_mul_of_nonneg_right h (by positivity))
  rw [← e] at hs
  change ∑ t, v t ^ 2 ≤ _
  by_cases hz : ∑ t, v t ^ 2 = 0
  · rw [hz]; positivity
  apply le_of_mul_le_mul_left _ (lt_of_le_of_ne (by positivity) (Ne.symm hz))
  linarith only [hs]

omit [Field K] [DecidableEq K] in
private lemma boundedEnergy (f : α → ℝ) {A : ℝ} (hf : ∀ x, |f x| ≤ A)
    (hc : (Fintype.card α : ℝ) ≤ Q) :
    ∑ x, f x ^ 2 ≤ Q * A ^ 2 := by
  apply le_trans _ (mul_le_mul_of_nonneg_right hc (sq_nonneg _))
  simpa using sum_le_sum (s := univ) (fun x _ =>
    show f x ^ 2 ≤ A ^ 2 by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hf x) _)

private lemma blockBound (hq : Fintype.card K % 4 = 1)
    (p : α → K) (r : β → K) (hp : Two p) (hr : Two r)
    (hα : (Fintype.card α : ℝ) ≤ Q)
    (f : α → ℝ) (g : β → ℝ) {A M : ℝ} (ha : 0 ≤ A) (hm : 0 ≤ M)
    (hf : ∀ x, |f x| ≤ A) (hg : ∑ z, g z ^ 2 ≤ Q * M ^ 2)
    (w : K → ℝ) (hw : ∀ t, |w t| ≤ 1) :
    |∑ z, ∑ x, g z * f x * block w (p x) (r z)| ≤ 2 * A * M * Q ^ 2 := by
  have e : (∑ z, ∑ x, g z * f x * block w (p x) (r z)) =
      ∑ t, (w t * liftSum p f t) * liftSum r g t := by
    simp only [block, liftSum, mul_sum, sum_mul]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun z _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun t _ => sum_congr rfl fun x _ => by ring
  rw [e]
  have h : ∑ t, (w t * liftSum p f t) ^ 2 ≤ 2 * Q * (Q * A ^ 2) := by
    refine le_trans ?_ ((liftEnergy hq p hp f).trans
      (mul_le_mul_of_nonneg_left (boundedEnergy f hf hα) (by positivity)))
    refine sum_le_sum fun t _ => ?_
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (by
      simpa using pow_le_pow_left₀ (abs_nonneg _) (hw t) 2)
  have j := (liftEnergy hq r hr g).trans
    (mul_le_mul_of_nonneg_left hg (by positivity))
  apply abs_le_of_sq_le_sq _ (by positivity)
  exact (sum_mul_sq_le_sq_mul_sq ..).trans
    ((mul_le_mul h j (by positivity) (by positivity)).trans_eq (by ring))

end Energy

private lemma csub (hq : Fintype.card K % 4 = 1) (x y : K) : χ (x - y) = χ (y - x) := by
  rw [← neg_sub y x, cn hq]

@[simp] private lemma cz : χ 0 = 0 := by simp [ch]

@[simp] private lemma co : χ 1 = 1 := by simp [ch]

private lemma cdiv (x : K) {y : K} (hy : y ≠ 0) : χ (x / y) = χ x * χ y := by
  rw [← cmul, show x / y = x * y * (y⁻¹) ^ 2 by field_simp,
    cmul, csq (inv_ne_zero hy), mul_one]

private lemma c2 {x : K} (hx : x ≠ 0) : χ x ^ 2 = 1 := by rw [sq, ← cmul, ← sq, csq hx]

private lemma fiberCard (hk : ringChar K ≠ 2) (r n : K) :
    ((univ.filter fun y : K => y * (r - y) = n).card : ℝ) = χ (r ^ 2 - 4 * n) + 1 := by
  have h := Ring.two_ne_zero hk
  unfold ch
  have e : ((univ.filter fun y : K => y * (r - y) = n).card : ℤ) =
      quadraticChar K (r ^ 2 - 4 * n) + 1 := by
    rw [← quadraticChar_card_sqrts hk, Nat.cast_inj, Set.toFinset_ofPred]
    refine card_bij (fun y _ => 2 * y - r) ?_ ?_ ?_
    · intro y hy
      simp only [mem_filter, mem_univ, true_and]
      linear_combination -4 * (mem_filter.mp hy).2
    · intro u _ v _ huv
      exact mul_left_cancel₀ h (sub_left_inj.mp huv)
    intro x hx
    refine ⟨(x + r) / 2, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    · field_simp
      linear_combination -(mem_filter.mp hx).2
    field_simp
    ring
  exact_mod_cast e

private lemma fiberSum (n : K) (f g : K → ℝ) (hf : f 0 = 0) :
    ∑ y, f y * g (y + n / y) =
      ∑ r, (∑ y ∈ univ.filter (fun y => y * (r - y) = n), f y) * g r := by
  simp only [sum_filter, sum_mul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : y = 0
  · simp [hy, hf]
  have e (r : K) : y * (r - y) = n ↔ y + n / y = r := by
    rw [add_comm, ← eq_sub_iff_add_eq, div_eq_iff hy, mul_comm]
    exact eq_comm
  simp [e]

/-- Quadratic change of variables for the cubic sum, including singular fibers. -/
theorem ell_landen (hq : Fintype.card K % 4 = 1) (u v : K) :
    ell (u ^ 2) (v ^ 2) = ell ((u + v) ^ 2) ((u - v) ^ 2) := by
  let n := u ^ 2 * v ^ 2
  let d := u ^ 2 + v ^ 2
  have hk := Basic.ringChar_ne_two_of_card_mod_four hq
  have e : ell (u ^ 2) (v ^ 2) = ∑ r, χ (r ^ 2 - 4 * n) * χ (r - d) := by
    have h := fiberSum n (fun y => if y = 0 then 0 else 1) (fun r => χ (r - d)) (by simp)
    have he (y : K) : χ y * χ (y - u ^ 2) * χ (y - v ^ 2) =
        (if y = 0 then 0 else 1 : ℝ) * χ (y + n / y - d) := by
      by_cases hy : y = 0
      · simp [hy]
      rw [ite_eq_right hy, one_mul, show y + n / y - d =
        (y - u ^ 2) * (y - v ^ 2) / y by unfold n d; field_simp; ring, cdiv _ hy, cmul]
      ring
    have hz : ∑ r, χ (r - d) = 0 := by
      change ∑ r, χ (Equiv.subRight d r) = 0
      rw [Equiv.sum_comp]
      unfold ch
      rw [← Int.cast_sum, quadraticChar_sum_zero hk, Int.cast_zero]
    have hc (r : K) : ∑ y ∈ univ.filter (fun y => y * (r - y) = n),
        (if y = 0 then 0 else 1 : ℝ) =
        (χ (r ^ 2 - 4 * n) + 1) - (if n = 0 then 1 else 0) := by
      rw [← fiberCard hk]
      simp only [show ∀ y : K, (if y = 0 then 0 else 1 : ℝ) =
        1 - (if y = 0 then 1 else 0) by intro y; split <;> simp, sum_sub_distrib]
      simp [eq_comm]
    simp only [ell, block, he, h, hc, sub_mul, add_mul, one_mul, sum_sub_distrib,
      sum_add_distrib, ← mul_sum, hz, mul_zero, add_zero, sub_zero]
  rw [e, ell, block]
  refine Fintype.sum_equiv (Equiv.subLeft d) _ _ fun r => ?_
  change _ = χ (d - r) * χ (d - r - _) * χ (d - r - _)
  rw [csub hq r d, show r ^ 2 - 4 * n = (d - r - (u + v) ^ 2) * (d - r - (u - v) ^ 2) by
    unfold n d; ring, cmul]
  ring

private def phi (a : K) := (a - 1) ^ 2 / a

private def psi (u : K) := ((u + 1) / (u - 1)) ^ 2

private def fourRoots (a z x : K) :=
  χ (x - z) * χ (a * x - z) * χ (x - 1) * χ (a * x - 1)

private lemma ell_scale (u v : K) (c : K) (hc : c ≠ 0) :
    ell (u * c ^ 2) (v * c ^ 2) = ell u v := by
  unfold ell block
  symm
  refine Fintype.sum_equiv (Equiv.mulRight₀ _ (pow_ne_zero 2 hc)) _ _ fun t => ?_
  simp only [Equiv.mulRight₀_apply, ← sub_mul, cmul _ (c ^ 2), csq hc, mul_one]

private lemma quotient (hq : Fintype.card K % 4 = 1) (u v : K)
    (hu : u ^ 2 ≠ 1) (hv : v ^ 2 ≠ 1) :
    ∑ r, χ (r + 2 * (u * v)) * (χ (r - (u ^ 2 + v ^ 2)) * χ (r - (u ^ 2 * v ^ 2 + 1))) =
      ell (psi u) (psi (-v)) := by
  have e : ∑ r, χ (r + 2 * (u * v)) *
      (χ (r - (u ^ 2 + v ^ 2)) * χ (r - (u ^ 2 * v ^ 2 + 1))) =
      ell ((u + v) ^ 2) ((u * v + 1) ^ 2) := by
    unfold ell block
    refine Fintype.sum_equiv (Equiv.addRight (2 * (u * v))) _ _ fun t => ?_
    rw [show Equiv.addRight (2 * (u * v)) t = t + 2 * (u * v) from rfl, mul_assoc]
    rw [show t + 2 * (u * v) - (u + v) ^ 2 = t - (u ^ 2 + v ^ 2) by ring,
      show t + 2 * (u * v) - (u * v + 1) ^ 2 = t - (u ^ 2 * v ^ 2 + 1) by ring]
  have h : u - 1 ≠ 0 := sub_ne_zero.mpr fun e => hu (by rw [e, one_pow])
  have k : v + 1 ≠ 0 := fun e => hv (by rw [eq_neg_of_add_eq_zero_left e]; norm_num)
  have l : -v - 1 ≠ 0 := by rw [show -v - 1 = -(v + 1) by ring]; exact neg_ne_zero.mpr k
  rw [e, ell_landen hq, ← ell_scale (psi u) (psi (-v)) _ (mul_ne_zero h k)]
  congr 1 <;> unfold psi <;> field_simp <;> ring

private lemma weightedQuartic (hq : Fintype.card K % 4 = 1) (u v : K)
    (hn : u ≠ 0) (hm : v ≠ 0) (hu : u ^ 2 ≠ 1) (hv : v ^ 2 ≠ 1) :
    ∑ x, χ x * fourRoots (u ^ 2) (v ^ 2) x =
      ell (psi u) (psi v) + ell (psi u) (psi (-v)) := by
  let a := u ^ 2
  let z := v ^ 2
  let g := fun r => χ (r - (a + z)) * χ (r - (a * z + 1))
  have ha : a ≠ 0 := pow_ne_zero _ hn
  have hf := fiberSum (a * z) χ g cz
  have h (r : K) : ∑ y ∈ univ.filter (fun y => y * (r - y) = a * z), χ y =
      χ (r + 2 * (u * -v)) + χ (r + 2 * (u * v)) := by
    have e : univ.filter (fun y => y ^ 2 = a * z) = {-(u * v), u * v} := by
      ext y
      simp [a, z, ← mul_pow, sq_eq_sq_iff_eq_or_eq_neg, or_comm]
    have hd : -(u * v) ≠ u * v := fun hh =>
      mul_ne_zero (Ring.two_ne_zero (Basic.ringChar_ne_two_of_card_mod_four hq))
        (mul_ne_zero hn hm) (by rw [two_mul, ← neg_eq_iff_add_eq_zero]; exact hh)
    have ht := rootTransfer (Basic.ringChar_ne_two_of_card_mod_four hq) r (a * z)
    rw [e, sum_pair hd] at ht
    rw [mul_neg]
    exact ht
  simp only [h, add_mul, sum_add_distrib] at hf
  have e := quotient hq u (-v) hu (by rwa [neg_sq])
  rw [neg_neg, neg_sq] at e
  rw [← e, ← quotient hq u v hu hv]
  refine Eq.trans ?_ hf
  refine Fintype.sum_equiv (Equiv.mulLeft₀ a ha) _ _ fun x => ?_
  change χ x * fourRoots a z x = χ (a * x) * g (a * x + a * z / (a * x))
  rw [cmul, show χ a = 1 from csq hn, one_mul]
  by_cases hx : x = 0
  · simp [hx]
  congr 1
  unfold g fourRoots
  rw [show a * x + a * z / (a * x) - (a + z) = (x - 1) * (a * x - z) / x by
    field_simp; ring, show a * x + a * z / (a * x) - (a * z + 1) =
    (x - z) * (a * x - 1) / x by field_simp; ring, cdiv _ hx, cdiv _ hx, cmul, cmul]
  linear_combination -χ (x - z) * χ (a * x - z) * χ (x - 1) * χ (a * x - 1) * c2 hx

private lemma quartic (hq : Fintype.card K % 4 = 1) {a z : K} (ha : a ≠ 0)
    (hz : z ≠ 0) (ha' : a ≠ 1) (hz' : z ≠ 1) (hne : a ≠ z)
    (ea : χ a = 1) (ez : χ z = 1) :
    ∑ x, fourRoots a z x = ell (phi a) (phi z) - 1 := by
  let c := (a - 1) * (z - 1) / (a * z)
  have hc : c ≠ 0 := div_ne_zero
    (mul_ne_zero (sub_ne_zero.mpr ha') (sub_ne_zero.mpr hz')) (mul_ne_zero ha hz)
  let b := a * c
  let d := c * (a - z)
  have hd : d ≠ 0 := mul_ne_zero hc (sub_ne_zero.mpr hne)
  let f := fun x => χ x * χ (x - phi a) * χ (x - phi z)
  have hb : f b = 1 := by
    unfold f
    rw [← cmul, ← cmul, show b * (b - phi a) * (b - phi z) = -(d ^ 2) * (a / z) by
      unfold b d phi c; field_simp; ring, cmul, cn hq, csq hd, cdiv _ hz, ea, ez, one_mul,
      one_mul]
  have he : ∑ x ∈ univ.erase 1, fourRoots a z x = ∑ t ∈ univ.erase b, f t := by
    refine sum_bij (fun x _ => b + d / (x - 1)) ?_ ?_ ?_ ?_
    · intro x hx
      have h := sub_ne_zero.mpr (mem_erase.mp hx).1
      simp [div_ne_zero hd h]
    · intro x hx y hy h
      have e := congrArg (fun u => d / u) (add_left_cancel h)
      rwa [div_div_cancel₀ hd, div_div_cancel₀ hd, sub_left_inj] at e
    · intro t ht
      have h := sub_ne_zero.mpr (mem_erase.mp ht).1
      refine ⟨1 + d / (t - b), by simp [div_ne_zero hd h], ?_⟩
      rw [add_sub_cancel_left, div_div_cancel₀ hd]
      ring
    intro x hx
    have h := sub_ne_zero.mpr (mem_erase.mp hx).1
    let t := b + d / (x - 1)
    have h' : d / (x - 1) ^ 2 ≠ 0 := div_ne_zero hd (pow_ne_zero _ h)
    have ht : t * (t - phi a) * (t - phi z) =
        -((d / (x - 1) ^ 2) ^ 2) * ((x - z) * (a * x - z) * (x - 1) * (a * x - 1)) /
          (a * z) := by
      unfold t b d c phi
      field_simp
      ring
    change fourRoots a z x = f t
    unfold f fourRoots
    rw [← cmul, ← cmul, ← cmul, ← cmul, ← cmul, ht,
      cdiv _ (mul_ne_zero ha hz), cmul (-_), cn hq, csq h', cmul a z, ea, ez, one_mul,
      one_mul, mul_one]
  rw [← sum_erase_add _ _ (mem_univ 1), he,
    show fourRoots a z 1 = 0 by simp [fourRoots], add_zero]
  exact eq_sub_of_add_eq (hb ▸ sum_erase_add univ f (mem_univ b))

private def raw (a z x : K) := (1 + χ x) * χ (x - z) * χ (a * x - z)

private lemma invRaw (hq : Fintype.card K % 4 = 1) {z : K}
    (ez : χ z = 1) {a : K} (ea : χ a = 1) (t : K) :
    raw a z (z / t) = (1 + χ t) * χ (t - 1) * χ (t - a) := by
  unfold raw
  by_cases ht : t = 0
  · simp [ht, cn hq, ea, ez]
  rw [show z / t - z = z * (1 - t) / t by field_simp,
    show a * (z / t) - z = z * (a - t) / t by field_simp,
    cdiv _ ht, cdiv _ ht, cdiv _ ht, cmul, cmul, ez, csub hq 1, csub hq a]
  linear_combination (1 + χ t) * χ (t - 1) * χ (t - a) * c2 ht

private lemma noMask (hq : Fintype.card K % 4 = 1) {z a : K}
    (hz : z ≠ 0) (ez : χ z = 1) (ha' : a ≠ 1) (ea : χ a = 1) :
    ∑ x, raw a z x = -1 + R * V a := by
  have he : ∑ x, raw a z x = ∑ t, (1 + χ t) * χ (t - 1) * χ (t - a) := by
    symm
    refine Fintype.sum_equiv ((Equiv.inv K).trans (Equiv.mulLeft₀ z hz)) _ _ fun t => ?_
    simpa only [div_eq_mul_inv, Equiv.trans_apply, Equiv.inv_apply, Equiv.mulLeft₀_apply] using
      (invRaw hq ez ea t).symm
  have hu : ∑ t, χ (t - 1) * χ (t - a) = -1 := by
    simp_rw [csub hq _ 1]
    unfold ch
    exact_mod_cast Basic.sum_quadraticChar_mul_sub hq ha'.symm
  rw [he, legendreV, mul_div_cancel₀ _ (by positivity : R ≠ 0)]
  simp only [add_mul, one_mul, sum_add_distrib, hu]
  simp only [ch, map_mul, Int.cast_mul]

private def maskBlock (a z : K) :=
  block (fun t => χ (t - 1)) a z + block (fun t => χ t * χ (t - 1)) a z

private lemma oneMask (hq : Fintype.card K % 4 = 1) {z a : K}
    (hz : z ≠ 0) (ez : χ z = 1) (ea : χ a = 1) :
    ∑ x, raw a z x * χ (x - 1) = maskBlock a z := by
  simp only [maskBlock, block, ← sum_add_distrib]
  symm
  refine Fintype.sum_equiv ((Equiv.inv K).trans (Equiv.mulLeft₀ z hz)) _ _ fun t => ?_
  rw [show ((Equiv.inv K).trans (Equiv.mulLeft₀ z hz)) t = z / t from (div_eq_mul_inv ..).symm,
    invRaw hq ez ea]
  by_cases ht : t = 0
  · simp [ht, cn hq, ea, ez]
  rw [show z / t - 1 = (z - t) / t by field_simp, cdiv _ ht, csub hq z]
  linear_combination -χ (t - 1) * χ (t - a) * χ (t - z) * c2 ht

private lemma otherMask (hq : Fintype.card K % 4 = 1) {z a : K}
    (hz : z ≠ 0) (ez : χ z = 1) (ha : a ≠ 0) (ea : χ a = 1) :
    ∑ x, raw a z x * χ (a * x - 1) = maskBlock a⁻¹ z := by
  have ei : χ a⁻¹ = 1 := by rw [← one_div, cdiv _ ha, co, ea, one_mul]
  rw [← oneMask hq hz ez ei]
  refine Fintype.sum_equiv (Equiv.mulLeft₀ a ha) _ _ fun x => ?_
  simp only [Equiv.mulLeft₀_apply, raw, inv_mul_cancel_left₀ ha, cmul a x, ea]
  ring

private def chartSum (a z : K) :=
  ∑ x ∈ T, if a * x ∈ T then χ (x - z) * χ (a * x - z) else 0

private def full (a z x : K) := raw a z x * (1 + χ (x - 1)) * (1 + χ (a * x - 1))

private lemma absMul {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |x * y| ≤ 1 := by
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) hx).trans hy

private lemma chartError {a : K} (ha : a ≠ 0) (ea : quadraticChar K a = 1) (z : K) :
    |8 * chartSum a z - ∑ x, full a z x| ≤ 48 := by
  let f := fun x : K => if x ∈ T then
    (if a * x ∈ T then χ (x - z) * χ (a * x - z) else 0) else 0
  let bad : Finset K := {0, 1, a⁻¹}
  have e : chartSum a z = ∑ x, f x := by
    simp only [f, ← sum_filter, filter_mem_eq_inter, univ_inter, chartSum]
  have ok (x : K) (hx : x ∉ bad) : 8 * f x - full a z x = 0 := by
    simp only [bad, mem_insert, mem_singleton, not_or] at hx
    have hn : a * x - 1 ≠ 0 := sub_ne_zero.mpr fun h =>
      hx.2.2 (by rw [← inv_mul_cancel_left₀ ha x, h, mul_one])
    simp only [f, full, raw, localSet, mem_filter, mem_univ, true_and, map_mul, ea,
      one_mul, ch]
    rcases quadraticChar_dichotomy hx.1 with h | h <;>
      rcases quadraticChar_dichotomy (sub_ne_zero.mpr hx.2.1) with i | i <;>
      rcases quadraticChar_dichotomy hn with j | j <;> norm_num [h, i, j]
    ring
  rw [e, mul_sum, ← sum_sub_distrib, ← sum_subset (subset_univ bad) (fun x _ => ok x)]
  have hc : bad.card ≤ 3 := by
    exact (card_insert_le ..).trans (Nat.add_le_add_right card_le_two 1)
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _ 16 ?_).trans ?_)
  · intro x _
    have hf : |f x| ≤ 1 := by
      simp only [f]
      split_ifs <;> first | exact absMul (cb _) (cb _) | norm_num
    have hh (x : K) : |1 + χ x| ≤ 2 := (abs_add_le ..).trans (by rw [abs_one]; linarith [cb x])
    have hu : |full a z x| ≤ 8 := by
      unfold full raw
      simp only [abs_mul]
      rw [show (8 : ℝ) = 2 * 1 * 1 * 2 * 2 by norm_num]
      gcongr <;> first | exact hh _ | exact cb _
    rw [abs_sub_comm]
    apply (abs_sub ..).trans
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    linarith
  rw [nsmul_eq_mul]
  have : (bad.card : ℝ) ≤ 3 := by exact_mod_cast hc
  linarith

private lemma fullEq (hq : Fintype.card K % 4 = 1) {z a : K}
    (hz : z ≠ 0) (ez : χ z = 1) (ha : a ≠ 0) (ea : χ a = 1) (ha' : a ≠ 1) :
    ∑ x, full a z x = (-1 + R * V a) + maskBlock a z + maskBlock a⁻¹ z +
      ∑ x, fourRoots a z x + ∑ x, χ x * fourRoots a z x := by
  rw [← noMask hq hz ez ha' ea, ← oneMask hq hz ez ea, ← otherMask hq hz ez ha ea]
  simp only [← sum_add_distrib]
  exact sum_congr rfl fun x _ => by unfold full raw fourRoots; ring

omit [Field K] [DecidableEq K] in
private lemma smallSum (f : K → ℝ) (hf : ∀ x, |f x| ≤ 1) : |∑ x, f x| ≤ Q := by
  refine (abs_sum_le_sum_abs ..).trans ?_
  simpa using sum_le_sum (s := univ) (fun x _ => hf x)

private lemma quarticError (hq : Fintype.card K % 4 = 1) {a z : K} (ha : a ≠ 0)
    (hz : z ≠ 0) (ha' : a ≠ 1) (hz' : z ≠ 1) (ea : χ a = 1) (ez : χ z = 1) :
    |∑ x, fourRoots a z x - ell (phi a) (phi z)| ≤
      1 + if a = z then 2 * Q else 0 := by
  split
  · have h := smallSum (fourRoots a z)
      (fun _ => absMul (absMul (absMul (cb _) (cb _)) (cb _)) (cb _))
    unfold ell block
    refine (abs_sub ..).trans ((add_le_add h
      (smallSum _ (fun _ => absMul (absMul (cb _) (cb _)) (cb _)))).trans ?_)
    linarith
  rename_i he
  rw [quartic hq ha hz ha' hz' he ea ez]
  simp

private def reg (x : K) := x ≠ 1 ∧ quadraticChar K x = 1

private lemma sqReg (a : S) : reg a.val := memQ.mp a.property

private lemma ptReg (z : T) : reg z.val := by
  obtain ⟨h, i⟩ := (mem_filter.mp z.property).2
  exact ⟨sub_ne_zero.mp (nz i), h⟩

private def rt (x : K) : K :=
  if h : IsSquare x then Classical.choose h else 0

private lemma rtSq {x : K} (h : reg x) : rt x ^ 2 = x := by
  have hs := (quadraticChar_one_iff_isSquare (nz h.2)).mp h.2
  rw [rt, dite_eq_left hs, sq, ← Classical.choose_spec hs]

private lemma rtN {x : K} (h : reg x) : rt x ≠ 0 :=
  fun e => nz h.2 (by rw [← rtSq h, e, zero_pow (by decide)])

private lemma rtOne {x : K} (h : reg x) : rt x ^ 2 ≠ 1 := by rw [rtSq h]; exact h.1

private def modelSum (a z : K) :=
  (-1 + R * V a) + maskBlock a z + maskBlock a⁻¹ z + ell (phi a) (phi z) +
    (ell (psi (rt a)) (psi (rt z)) + ell (psi (rt a)) (psi (-rt z)))

private lemma modelError (hq : Fintype.card K % 4 = 1) {a z : K} (ha : reg a) (hz : reg z) :
    |8 * chartSum a z - modelSum a z| ≤ 49 + if a = z then 2 * Q else 0 := by
  have ea : χ a = 1 := by simp [ch, ha.2]
  have ez : χ z = 1 := by simp [ch, hz.2]
  have h := weightedQuartic hq _ _ (rtN ha) (rtN hz) (rtOne ha) (rtOne hz)
  rw [rtSq ha, rtSq hz] at h
  refine (abs_sub_le _ (∑ x, full a z x) _).trans ?_
  apply le_trans (add_le_add (chartError (nz ha.2) ha.2 z) le_rfl)
  rw [fullEq hq (nz hz.2) ez (nz ha.2) ea ha.1, h, modelSum, add_sub_add_right_eq_sub,
    add_sub_add_left_eq_sub]
  linarith only [quarticError hq (nz ha.2) (nz hz.2) ha.1 hz.1 ea ez]

section Maps

variable {α : Type} (p : α → K) (hi : Function.Injective p)

omit [Field K] [Fintype K] [DecidableEq K] in
include hi in
private lemma simpleMap : Two p := fun _ _ h => .inl (hi h)

include hi in
private lemma phiMap (hr : ∀ x : α, reg (p x)) : Two (fun x => phi (p x)) := by
  intro x y hy
  have h (w : α) (hw : phi (p w) = phi (p x)) (hn : w ≠ x) : p w * p x = 1 := by
    have hx := nz (hr x).2
    have hw' := nz (hr w).2
    unfold phi at hw
    field_simp at hw
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (p w - p x) * (p w * p x - 1) = 0 by
      linear_combination hw)).resolve_left
    exact sub_ne_zero.mpr (hi.ne hn)
  exact or_iff_not_imp_left.mpr fun hn w hw hw' =>
    hi (mul_right_cancel₀ (nz (hr x).2) ((h w hw hw').trans (h y hy hn).symm))

include hi in
private lemma psiMap (hr : ∀ x : α, reg (p x)) (hq : Fintype.card K % 4 = 1)
    (u : α → K) (hu : ∀ x, u x ^ 2 = p x) : Two (fun x => psi (u x)) := by
  intro x y hy
  have h2 := Ring.two_ne_zero (Basic.ringChar_ne_two_of_card_mod_four hq)
  have hn (i) : u i - 1 ≠ 0 :=
    sub_ne_zero.mpr fun h => (hr i).1 (by rw [← hu, h, one_pow])
  have h (w : α) (hw : psi (u w) = psi (u x)) (hne : w ≠ x) : u w * u x = 1 := by
    have hx := hn x
    have hw' := hn w
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hw with e | e
    · field_simp at e
      have he : u w = u x := by
        apply mul_left_cancel₀ h2
        linear_combination -e
      exact (hne (hi (by rw [← hu, ← hu, he]))).elim
    field_simp at e
    apply mul_left_cancel₀ h2
    linear_combination e
  have hx : u x ≠ 0 := fun e => nz (hr x).2 (by rw [← hu, e, zero_pow (by decide)])
  refine or_iff_not_imp_left.mpr fun he w hw hw' => hi ?_
  rw [← hu, ← hu, mul_right_cancel₀ hx ((h w hw hw').trans (h y hy he).symm)]

end Maps

omit [Field K] [DecidableEq K] in
private lemma size (s : Finset K) : (Fintype.card s : ℝ) ≤ Q := by
  rw [Fintype.card_coe]
  exact_mod_cast card_le_univ s

private def coeffV (a : S) : ℝ := signAt a.val * V a.val

private lemma coeffBound (hq : Fintype.card K % 4 = 1) (a : S) : |coeffV a| ≤ 2 := by
  rw [coeffV, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (cb (1 - a.val))).trans (hasse hq a.property)

omit [Field K] [DecidableEq K] in
private lemma sumBound (s : Finset K) (g : s → ℝ) {M : ℝ} (hm : 0 ≤ M)
    (hg : ∑ z, g z ^ 2 ≤ Q * M ^ 2) : |∑ z, g z| ≤ Q * M := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : s => (1 : ℝ)) g
  simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one] at h
  apply abs_le_of_sq_le_sq _ (by positivity)
  exact h.trans ((mul_le_mul (size s) hg (by positivity) (by positivity)).trans_eq (by ring))

private lemma constantBound (hq : Fintype.card K % 4 = 1)
    (g : T → ℝ) {M : ℝ} (hm : 0 ≤ M) (hg : ∑ z, g z ^ 2 ≤ Q * M ^ 2) :
    |∑ z, ∑ a : S, g z * coeffV a * (-1 + R * V a.val)| ≤ 6 * M * Q ^ 2 := by
  have hr : R ≤ Q := by
    have : 1 ≤ Q := by exact_mod_cast Fintype.card_pos (α := K)
    exact (Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩)
  have hs : |∑ a : S, coeffV a * (-1 + R * V a.val)| ≤ 6 * Q := by
    have e (a : S) : coeffV a * (-1 + R * V a.val) =
        -coeffV a + R * (signAt a.val * V a.val ^ 2) := by unfold coeffV; ring
    simp only [e, sum_add_distrib, sum_neg_distrib, ← mul_sum]
    apply (abs_add_le ..).trans
    rw [abs_neg, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
      sum_coe_sort S (fun a => signAt a * V a ^ 2)]
    refine (add_le_add (sumBound S _ (by norm_num) (boundedEnergy _ (coeffBound hq) (size S)))
      (mul_le_mul_of_nonneg_left (abs_sum_signed_sq hq) (by positivity))).trans ?_
    linarith only [hr, Real.sq_sqrt (by positivity : 0 ≤ Q)]
  simp only [mul_assoc, ← mul_sum, ← sum_mul, abs_mul]
  exact (mul_le_mul (sumBound T g hm hg) hs (abs_nonneg _) (by positivity)).trans_eq (by ring)

private lemma modelBound (hq : Fintype.card K % 4 = 1)
    (g : T → ℝ) {M : ℝ} (hm : 0 ≤ M) (hg : ∑ z, g z ^ 2 ≤ Q * M ^ 2) :
    |∑ z, ∑ a : S, g z * coeffV a * modelSum a.val z.val| ≤ 34 * M * Q ^ 2 := by
  have b (p : S → K) (r : T → K) (hp : Two p) (hr : Two r) (w : K → ℝ)
      (hw : ∀ x, |w x| ≤ 1) := blockBound hq p r hp hr (size S) coeffV g
    (by norm_num) hm (coeffBound hq) hg w hw
  have m (p : S → K) (hp : Two p) :
      |∑ z, ∑ a : S, g z * coeffV a * maskBlock (p a) z.val| ≤ 8 * M * Q ^ 2 := by
    have r := simpleMap (fun z : T => z.val) Subtype.val_injective
    simp only [maskBlock, mul_add, sum_add_distrib]
    refine (abs_add_le ..).trans ((add_le_add (b _ _ hp r _ (fun _ => cb _))
      (b _ _ hp r _ (fun _ => absMul (cb _) (cb _)))).trans_eq ?_)
    ring
  have l := phiMap (fun x : S => x.val) Subtype.val_injective sqReg
  have r := phiMap (fun x : T => x.val) Subtype.val_injective ptReg
  have u := psiMap (fun x : S => x.val) Subtype.val_injective sqReg hq
    (fun x => rt x.val) (fun x => rtSq (sqReg x))
  have v := psiMap (fun x : T => x.val) Subtype.val_injective ptReg hq
    (fun x => rt x.val) (fun x => rtSq (ptReg x))
  have w := psiMap (fun x : T => x.val) Subtype.val_injective ptReg hq
    (fun x => -rt x.val) (fun x => by rw [neg_sq, rtSq (ptReg x)])
  have h := add_le_add (add_le_add (add_le_add (add_le_add (constantBound hq g hm hg)
    (m _ (simpleMap _ Subtype.val_injective)))
    (m (fun x => x.val⁻¹) (simpleMap _ (inv_injective.comp Subtype.val_injective))))
    (b _ _ l r _ cb)) (add_le_add (b _ _ u v _ cb) (b _ _ u w _ cb))
  apply le_trans _ (h.trans_eq (by ring))
  simp only [modelSum, ell, mul_add, sum_add_distrib]
  repeat' first | exact le_rfl | apply (abs_add_le ..).trans (add_le_add _ _)

private lemma signedChartBound (hq : Fintype.card K % 4 = 1)
    (g : T → ℝ) {M : ℝ} (hm : 0 ≤ M) (hg : ∑ z, g z ^ 2 ≤ Q * M ^ 2) :
    |∑ z, ∑ a : S, g z * coeffV a * chartSum a.val z.val| ≤ 17 * M * Q ^ 2 := by
  have he (z : T) : |∑ a : S, g z * coeffV a *
      (8 * chartSum a.val z.val - modelSum a.val z.val)| ≤ 102 * |g z| * Q := by
    have ha (a : S) : |g z * coeffV a * (8 * chartSum a.val z.val - modelSum a.val z.val)| ≤
        |g z| * 2 * (49 + if a.val = z.val then 2 * Q else 0) := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (coeffBound hq a) (abs_nonneg _))
        (modelError hq (sqReg a) (ptReg z)) (abs_nonneg _) (by positivity)
    refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (fun a _ => ha a)).trans ?_)
    let y : S := ⟨z.val, memQ.mpr (ptReg z)⟩
    have iffY (a : S) : a.val = z.val ↔ a = y := ⟨fun e => Subtype.ext e, by rintro rfl; rfl⟩
    simp only [← mul_sum, sum_add_distrib, iffY, sum_ite_eq', mem_univ, ite_true, sum_const,
      card_univ, nsmul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_left (size S) (abs_nonneg (g z))]
  have herr (v : T → ℝ) (hv : ∀ z, |v z| ≤ 102 * |g z| * Q) :
      |∑ z, v z| ≤ 102 * (Q * M) * Q := by
    refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (fun z _ => hv z)).trans ?_)
    rw [← sum_mul, ← mul_sum]
    have hu := sumBound T (fun z => |g z|) hm (by simpa only [sq_abs] using hg)
    gcongr
    exact (le_abs_self _).trans hu
  have he' := herr _ he
  have hb := modelBound hq g hm hg
  have e (z : T) (a : S) : g z * coeffV a * (8 * chartSum a.val z.val - modelSum a.val z.val) =
      8 * (g z * coeffV a * chartSum a.val z.val) - g z * coeffV a * modelSum a.val z.val := by
    ring
  simp only [e, sum_sub_distrib, ← mul_sum] at he'
  rw [abs_le] at hb he' ⊢
  constructor <;> linarith only [hb.1, hb.2, he'.1, he'.2]

private lemma edgeEq (hq : Fintype.card K % 4 = 1) (x y : T) :
    edge x y = χ (x.val - y.val) := projConfR_some_some hq _ _

private def triangleSum (i j : Fin 3) (z : T) :=
  ∑ x : T, ∑ y : T, edge x z * edge y z * edge x y * anchor i j x y

private lemma chartReindex (hq : Fintype.card K % 4 = 1) (x z : T) :
    ∑ y : T, edge x z * edge y z * edge x y * anchor 0 1 x y =
      ∑ a : S, coeffV a *
        (if a.val * x.val ∈ T then χ (x.val - z.val) * χ (a.val * x.val - z.val) else 0) := by
  let f (a : K) := signAt a * V a * (χ (x.val - z.val) * χ (a * x.val - z.val))
  have hx := (ptReg x).2
  have hn := nz hx
  have e : ∑ a : S, coeffV a *
      (if a.val * x.val ∈ T then χ (x.val - z.val) * χ (a.val * x.val - z.val) else 0) =
      ∑ a ∈ (S).filter (fun a => a * x.val ∈ T), f a := by
    rw [sum_filter, ← sum_coe_sort S]
    exact sum_congr rfl fun a _ => by simp [f, coeffV]
  rw [e, ← add_sum_erase univ _ (mem_univ x), edgeEq hq x x, sub_self, cz, mul_zero,
    zero_mul, zero_add]
  refine sum_bij (fun y _ => y.val / x.val) ?_ ?_ ?_ ?_
  · intro y hy
    refine mem_filter.mpr ⟨memQ.mpr ⟨?_, ?_⟩, by rw [div_mul_cancel₀ _ hn]; exact y.property⟩
    · exact fun h => (mem_erase.mp hy).1 (Subtype.ext ((div_eq_one_iff_eq hn).mp h))
    rw [div_char hx, (ptReg y).2]
  · intro y _ w _ h
    exact Subtype.ext ((div_left_inj₀ hn).mp h)
  · intro a ha
    obtain ⟨hs, ht⟩ := mem_filter.mp ha
    refine ⟨⟨_, ht⟩, mem_erase.mpr ⟨fun h => (memQ.mp hs).1 ?_, mem_univ _⟩, ?_⟩
    · exact mul_right_cancel₀ hn ((congrArg Subtype.val h).trans (one_mul _).symm)
    exact mul_div_cancel_right₀ _ hn
  intro y _
  have hc : χ (x.val - y.val) = signAt (y.val / x.val) := by
    change _ = χ (1 - y.val / x.val)
    rw [show 1 - y.val / x.val = (x.val - y.val) / x.val by field_simp,
      cdiv _ hn, show χ x.val = 1 by simp [ch, hx], mul_one]
  unfold f
  rw [div_mul_cancel₀ _ hn, edgeEq hq, edgeEq hq, edgeEq hq, hc, (anchors hq x y).1]
  ring

private lemma triangleEq (hq : Fintype.card K % 4 = 1) (z : T) :
    triangleSum 0 1 z = ∑ a : S, coeffV a * chartSum a.val z.val := by
  simp only [triangleSum, chartReindex hq]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [← mul_sum, chartSum, ← sum_coe_sort T]

private lemma trianglePerm (hq : Fintype.card K % 4 = 1) (σ : Equiv.Perm (Fin 3)) (z : T) :
    triangleSum (σ 0) (σ 1) (permLocal hq σ z) = triangleSum 0 1 z := by
  let e := Equiv.ofBijective (permLocal hq σ)
    (Finite.injective_iff_bijective.mp (Row5FiniteFieldChart.permLocal_injective hq σ))
  symm
  unfold triangleSum
  refine Fintype.sum_equiv e _ _ fun x => Fintype.sum_equiv e _ _ fun y => ?_
  simp only [e, Equiv.ofBijective_apply, edge, edge_perm hq,
    Row12SignedPairCancellationPush.rotate hq]

private lemma triangleBound (hq : Fintype.card K % 4 = 1) (σ : Equiv.Perm (Fin 3))
    (g : T → ℝ) {M : ℝ} (hm : 0 ≤ M) (hg : ∑ z, g z ^ 2 ≤ Q * M ^ 2) :
    |∑ z, g z * triangleSum (σ 0) (σ 1) z| ≤ 17 * M * Q ^ 2 := by
  let e := Equiv.ofBijective (permLocal hq σ)
    (Finite.injective_iff_bijective.mp (Row5FiniteFieldChart.permLocal_injective hq σ))
  rw [← Equiv.sum_comp e]
  simpa only [Function.comp_apply, e, Equiv.ofBijective_apply, trianglePerm hq,
    triangleEq hq, mul_sum, mul_assoc] using
    signedChartBound hq (g ∘ e) hm (by
      exact (Equiv.sum_comp e (fun z => g z ^ 2)).trans_le hg)

private lemma diagEq (hq : Fintype.card K % 4 = 1) (z : T) :
    (L * opB1 K * L) z z =
      (triangleSum 0 1 z + triangleSum 0 2 z + triangleSum 1 2 z) / (4 * R) / Q := by
  rw [signed_diag hq]
  congr 1
  simp only [triangleSum, ← sum_add_distrib, sum_div]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [edgeEq hq, edgeEq hq, edgeEq hq, csub hq x.val z.val, csub hq y.val z.val]
  by_cases h : x = y
  · simp [h]
  simp only [opB0, of_apply, ite_eq_right h, anchor, refMark, ch]
  ring

private lemma cardLower (hq : Fintype.card K % 4 = 1) (h13 : 13 ≤ Fintype.card K) :
    Q ≤ 7 * (Fintype.card T : ℝ) := by
  have h := four_mul_card_localSet hq
  rw [Fintype.card_coe]
  exact_mod_cast (show Fintype.card K ≤ 7 * (T).card by omega)

/-- It suffices to bound the second moment of the weight. -/
theorem abs_weighted_signed_diag_l2_le (hq : Fintype.card K % 4 = 1)
    (h13 : 13 ≤ Fintype.card K) (g : T → ℝ) {M : ℝ} (hm : 0 ≤ M)
    (hg : ∑ z, g z ^ 2 ≤ Q * M ^ 2) :
    |(∑ z, g z * (L * opB1 K * L) z z) / Fintype.card T| ≤ 90 * M / R := by
  have perm (σ : Equiv.Perm (Fin 3)) (i j) (hi : σ 0 = i) (hj : σ 1 = j) :
      |∑ z, g z * triangleSum i j z| ≤ 17 * M * Q ^ 2 := by
    rw [← hi, ← hj]
    exact triangleBound hq σ g hm hg
  have h₁ : |∑ z, g z * triangleSum 0 1 z| ≤ 17 * M * Q ^ 2 :=
    perm 1 0 1 rfl rfl
  have h₂ : |∑ z, g z * triangleSum 0 2 z| ≤ 17 * M * Q ^ 2 :=
    perm (Equiv.swap 1 2) 0 2 (by decide) (by decide)
  have h₃ : |∑ z, g z * triangleSum 1 2 z| ≤ 17 * M * Q ^ 2 :=
    perm (Equiv.swap 0 1 * Equiv.swap 1 2) 1 2 (by decide) (by decide)
  have hc := cardLower hq h13
  have hp : 0 < (Fintype.card T : ℝ) := by linarith [show 0 < Q by positivity]
  simp only [diagEq hq, ← mul_div_assoc, mul_add, sum_add_distrib, ← sum_div, abs_div,
    Nat.abs_cast, abs_of_pos (by positivity : 0 < 4 * R)]
  apply le_trans (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right ((abs_add_le ..).trans (add_le_add
      ((abs_add_le ..).trans (add_le_add h₁ h₂)) h₃)) (by positivity)) (by positivity)) hp.le)
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hc hm]

/-- Root mean square of the signed diagonal. -/
theorem rms_signed_diag_le (hq : Fintype.card K % 4 = 1) (h13 : 13 ≤ Fintype.card K) :
    Real.sqrt ((∑ z, ((L * opB1 K * L) z z) ^ 2) / Fintype.card T) ≤ 90 / R := by
  let g := fun z => (L * opB1 K * L) z z
  let m := Real.sqrt ((∑ z, g z ^ 2) / Fintype.card T)
  have hp : 0 < (Fintype.card T : ℝ) := by
    linarith only [cardLower hq h13, show 0 < Q by positivity]
  have he : m ^ 2 = (∑ z, g z ^ 2) / Fintype.card T := Real.sq_sqrt (by positivity)
  have hg : ∑ z, g z ^ 2 ≤ Q * m ^ 2 := by
    rw [he, ← mul_div_assoc, le_div_iff₀ hp, mul_comm]
    exact mul_le_mul_of_nonneg_right (size T) (by positivity)
  have h := abs_weighted_signed_diag_l2_le hq h13 g (Real.sqrt_nonneg _) hg
  change |(∑ z, g z * g z) / Fintype.card T| ≤ 90 * m / R at h
  simp only [← sq, ← he, abs_of_nonneg (sq_nonneg m)] at h
  change m ≤ _
  by_cases hz : m = 0
  · rw [hz]; positivity
  apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hz))
  rw [div_mul_eq_mul_div, ← sq]
  exact h

/-- Uniform over all weights, with no centering or regularity assumption. -/
theorem abs_weighted_signed_diag_le (hq : Fintype.card K % 4 = 1)
    (h13 : 13 ≤ Fintype.card K) (g : T → ℝ) {M : ℝ} (hm : 0 ≤ M) (hg : ∀ z, |g z| ≤ M) :
    |(∑ z, g z * (L * opB1 K * L) z z) / Fintype.card T| ≤ 90 * M / R :=
  abs_weighted_signed_diag_l2_le hq h13 g hm (boundedEnergy g hg (size T))

/-- The mean absolute diagonal is small even before inserting a polynomial. -/
theorem mean_abs_signed_diag_le (hq : Fintype.card K % 4 = 1)
    (h13 : 13 ≤ Fintype.card K) :
    (∑ z, |(L * opB1 K * L) z z|) / Fintype.card T ≤ 90 / R := by
  let f := fun z : T => (L * opB1 K * L) z z
  let g := fun z => if 0 ≤ f z then (1 : ℝ) else -1
  have e (z) : g z * (L * opB1 K * L) z z = |(L * opB1 K * L) z z| := by
    change g z * f z = |f z|
    simp [g, abs_eq_max_neg]
    split <;> simp_all
    linarith
  have h := abs_weighted_signed_diag_le hq h13 g (show (0 : ℝ) ≤ 1 by norm_num)
    (fun z => by unfold g; split <;> norm_num)
  simp only [e, mul_one] at h
  exact (le_abs_self _).trans h

private lemma markNonneg (s : Centered) : 0 ≤ markMax s :=
  (abs_nonneg _).trans (Row12SingleMarkPairCancellationPush.abs_eval_le_markMax s
    (show |(0 : ℝ)| ≤ 2 by norm_num))

private lemma markBound (hq : Fintype.card K % 4 = 1) (s : Centered) (x : T) :
    |s.val.eval (vertexV K x)| ≤ markMax s :=
  Row12SingleMarkPairCancellationPush.abs_eval_le_markMax s
    (show |vertexV K x| ≤ 2 from abs_torusVertexV_le_two hq (localToUnit x))

theorem markMax_centeredCheb_le (m : ℕ) : markMax (centeredCheb m) ≤ (m : ℝ) + 2 := by
  refine csSup_le ?_ ?_
  · exact ⟨_, 0, ⟨by norm_num, by norm_num⟩, rfl⟩
  rintro _ ⟨t, ht, rfl⟩
  change |(chebUPoly (m + 1)).eval t| ≤ _
  rw [chebUPoly_eval, chebUHalf]
  have hu := Row5RuleAndCenterClosing.abs_eval_U_le (m + 1)
    (show |t / 2| ≤ 1 by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
                         linarith [abs_le.mpr ht])
  exact hu.trans_eq (by push_cast; ring)

theorem abs_bothEdges_one_le (hq : Fintype.card K % 4 = 1) (h13 : 13 ≤ Fintype.card K)
    (s : Centered) : |evaluate K (.bothEdges 1 s)| ≤ 90 * markMax s / R := by
  rw [bothEdges_one_trace]
  exact abs_weighted_signed_diag_le hq h13 _ (markNonneg s) (markBound hq s)

theorem abs_bothEdges_one_cheb_le (hq : Fintype.card K % 4 = 1) (h13 : 13 ≤ Fintype.card K)
    (m : ℕ) : |evaluate K (.bothEdges 1 (centeredCheb m))| ≤ 90 * (m + 2 : ℝ) / R := by
  apply (abs_bothEdges_one_le hq h13 _).trans
  gcongr
  exact markMax_centeredCheb_le m

/-- The all-ones correction has a minus sign when solving the chart identity for L². -/
theorem cubicTrace_eq (hq : Fintype.card K % 4 = 1) (p s : Centered) :
    cubicTrace K p s = normTrace (D K p * L * D K s * (L * B)) +
      (1 / 4 - 3 / (4 * Q)) * normTrace (D K p * L * D K s * L) -
      3 / (2 * Q) * normTrace (D K p * L * D K s * L * J) := by
  simp only [opB0_eq_localX_sq hq, cubicTrace, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one,
    normTrace_add', normTrace_smul', pow_succ, pow_zero, Matrix.one_mul, Matrix.mul_assoc]
  ring

private lemma chartPositive (hq : Fintype.card K % 4 = 1) (h13 : 13 ≤ Fintype.card K) :
    0 < (Fintype.card T : ℝ) := by
  linarith only [cardLower hq h13, show 0 < Q by positivity]

private lemma onesTrace (hq : Fintype.card K % 4 = 1) (h13 : 13 ≤ Fintype.card K)
    {A : ChartMat K} {m : ℝ} (h : matOpNormLe A m) : |normTrace (A * J)| ≤ m := by
  have he : (A * J).trace = (1 : T → ℝ) ⬝ᵥ A *ᵥ 1 := by
    simp [Matrix.trace, Matrix.mul_apply, dotProduct, mulVec, ChartToOpenPathComparison.chartOnes]
  have hp := chartPositive hq h13
  rw [normTrace, he, abs_div, Nat.abs_cast, div_le_iff₀ hp]
  refine (h.abs_dotProduct_mulVec_le _ _).trans_eq ?_
  simp only [dotProduct, Pi.one_apply, sum_const, card_univ, nsmul_eq_mul, mul_one,
    mul_assoc, Real.mul_self_sqrt hp.le]

theorem abs_cubic_rank_le (hq : Fintype.card K % 4 = 1) (h13 : 13 ≤ Fintype.card K)
    (p s : Centered) :
    |normTrace (D K p * L * D K s * L * J)| ≤ markMax p * markMax s := by
  have hd (r : Centered) : matOpNormLe (D K r) (markMax r) :=
    matOpNormLe_diagonal (markNonneg r) (markBound hq r)
  have hl := matOpNormLe_localX hq
  simpa using onesTrace hq h13
    (matOpNormLe_mul (matOpNormLe_mul (matOpNormLe_mul (hd p) hl) (hd s)) hl)

private lemma traceCheb (hq : Fintype.card K % 4 = 1) (h13 : 13 ≤ Fintype.card K)
    (m : ℕ) : |normTrace (D K (centeredCheb m))| ≤ 7 * (m + 2 : ℝ) / R := by
  have h := abs_normTrace_chartCheb_le hq h13 (show 2 ≤ m + 2 by omega)
  simpa [chartCheb, diagF, D, centeredCheb, chebUPoly_eval, chebUHalf] using h

private lemma mm (i : ℕ) : 0 ≤ markMax (centeredCheb i) := markNonneg _

/-- With two centered basis elements the two-vertex contribution is already O(1/q). -/
theorem abs_twoVertex_cheb_le (hq : Fintype.card K % 4 = 1) (h13 : 13 ≤ Fintype.card K)
    (i j : ℕ) :
    |normTrace (D K (centeredCheb i) * L * D K (centeredCheb j) * L)| ≤
      14 * (i + 2 : ℝ) * (j + 2 : ℝ) / Q := by
  let p := centeredCheb i
  let s := centeredCheb j
  have hv : |normTrace (D K (p.val * s.val))| ≤ (i + 2 : ℝ) * (j + 2 : ℝ) := by
    rw [D, normTrace, trace_diagonal]
    apply averageBound hq h13
    intro x
    rw [eval_mul, abs_mul]
    exact mul_le_mul ((markBound hq p x).trans (markMax_centeredCheb_le i))
      ((markBound hq s x).trans (markMax_centeredCheb_le j)) (abs_nonneg _) (by positivity)
  have hc : ((T).card : ℝ) / Q ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul, mul_comm]
    have := four_mul_card_localSet hq
    exact_mod_cast (show 4 * (T).card ≤ Fintype.card K by omega)
  rw [twoVertex_eq hq]
  refine (abs_sub ..).trans ?_
  simp only [abs_mul, abs_div, abs_one, Nat.abs_cast]
  refine (add_le_add (mul_le_mul hc (mul_le_mul (traceCheb hq h13 i)
    (traceCheb hq h13 j) (abs_nonneg _) (by positivity)) (by positivity) (by norm_num))
    (mul_le_mul_of_nonneg_left hv (by positivity))).trans ?_
  rw [div_mul_div_comm, Real.mul_self_sqrt (by positivity)]
  field_simp
  nlinarith

omit [DecidableEq K] in
private lemma scalarSmall (h13 : 13 ≤ Fintype.card K) :
    |1 / 4 - 3 / (4 * Q)| ≤ 1 / 4 := by
  have h : (13 : ℝ) ≤ Q := by exact_mod_cast h13
  rw [abs_le]
  constructor
  · field_simp
    linarith
  exact sub_le_self _ (by positivity)

theorem abs_cubic_sub_le (hq : Fintype.card K % 4 = 1) (h13 : 13 ≤ Fintype.card K)
    (p s : Centered) :
    |cubicTrace K p s - normTrace (D K p * L * D K s * (L * B))| ≤
      pairErr p s / R / 4 + 3 / (2 * Q) * (markMax p * markMax s) := by
  rw [cubicTrace_eq hq, sub_right_comm, add_sub_cancel_left, div_eq_inv_mul (_ / R)]
  refine (abs_sub ..).trans (add_le_add ?_ ?_)
  · rw [abs_mul, ← one_div]
    exact mul_le_mul (scalarSmall h13) (abs_twoVertex_le hq h13 p s) (abs_nonneg _) (by norm_num)
  rw [abs_mul, abs_of_pos (by positivity : 0 < 3 / (2 * Q))]
  exact mul_le_mul_of_nonneg_left (abs_cubic_rank_le hq h13 _ _) (by positivity)

theorem abs_cubic_cheb_sub_le (hq : Fintype.card K % 4 = 1) (h13 : 13 ≤ Fintype.card K)
    (i j : ℕ) :
    |cubicTrace K (centeredCheb i) (centeredCheb j) -
      normTrace (D K (centeredCheb i) * L * D K (centeredCheb j) * (L * B))| ≤
      5 * (i + 2 : ℝ) * (j + 2 : ℝ) / Q := by
  rw [cubicTrace_eq hq, sub_right_comm, add_sub_cancel_left]
  refine (abs_sub ..).trans ?_
  rw [abs_mul, abs_mul (3 / _), abs_of_pos (by positivity : 0 < 3 / (2 * Q))]
  have hu := (abs_cubic_rank_le hq h13 (centeredCheb i) (centeredCheb j)).trans
    (mul_le_mul (markMax_centeredCheb_le i) (markMax_centeredCheb_le j) (mm _) (by positivity))
  exact (add_le_add (mul_le_mul (scalarSmall h13) (abs_twoVertex_cheb_le hq h13 i j)
    (abs_nonneg _) (by norm_num)) (mul_le_mul_of_nonneg_left hu (by positivity))).trans_eq
    (by ring)

private lemma localEntry (hq : Fintype.card K % 4 = 1) (x y : T) :
    L x y = χ (x.val - y.val) / R := by
  simp only [localX, of_apply, projU, Matrix.smul_apply, smul_eq_mul,
    projConfR_some_some hq, ch, div_eq_inv_mul, mul_one]

/-- The unrestricted middle vertex gives a conference entry and a constant. -/
theorem sum_legendre_ratio (hq : Fintype.card K % 4 = 1) (x y : T) :
    ∑ z : K, χ (y.val - z) * V (z / x.val) = R * χ (y.val - x.val) + 1 / R := by
  let t := y.val / x.val
  have hx := nz (ptReg x).2
  have ex : χ x.val = 1 := by simp [ch, (ptReg x).2]
  have he : ∑ z : K, χ (y.val - z) * V (z / x.val) = ∑ a, χ (t - a) * V a := by
    symm
    refine Fintype.sum_equiv (Equiv.mulRight₀ _ hx) _ _ fun a => ?_
    rw [Equiv.mulRight₀_apply, mul_div_cancel_right₀ _ hx,
      show y.val - a * x.val = (t - a) * x.val by rw [sub_mul, div_mul_cancel₀ _ hx],
      cmul, ex, mul_one]
  have pair (b : K) : ∑ a, χ (t - a) * χ (b - a) = (if b = t then Q else 0) - 1 := by
    by_cases e : b = t
    · subst b
      have hh (a : K) : χ (t - a) * χ (t - a) = 1 - (if a = t then 1 else 0) := by
        by_cases h : a = t
        · simp [h]
        rw [← sq, c2 (sub_ne_zero.mpr (Ne.symm h)), ite_eq_right h, sub_zero]
      simp [hh, sum_sub_distrib]
    rw [ite_eq_right e, zero_sub]
    simp_rw [csub hq b]
    unfold ch
    exact_mod_cast Basic.sum_quadraticChar_mul_sub hq (Ne.symm e)
  have simple : ∑ b : K, χ b * χ (b - 1) = -1 := by
    have h : ∑ b : K, χ (0 - b) * χ (b - 1) = -1 := by
      unfold ch
      exact_mod_cast Basic.sum_quadraticChar_mul_sub hq zero_ne_one
    simpa only [zero_sub, cn hq] using h
  have term (a b : K) :
      χ (t - a) * χ (b * (b - 1) * (b - a)) =
        χ b * χ (b - 1) * (χ (t - a) * χ (b - a)) := by rw [cmul, cmul]; ring
  have ht : χ t = 1 := by
    rw [show t = y.val / x.val from rfl, cdiv _ hx, ex, mul_one]
    simp [ch, (ptReg y).2]
  have ht' : χ (t - 1) = χ (y.val - x.val) := by
    rw [show t - 1 = (y.val - x.val) / x.val by unfold t; field_simp,
      cdiv _ hx, ex, mul_one]
  rw [he]
  simp only [legendreV, ← mul_div_assoc, ← sum_div, mul_sum]
  change (∑ a, ∑ b : K, χ (t - a) * χ (b * (b - 1) * (b - a))) / R = _
  rw [sum_comm]
  simp only [term, ← mul_sum, pair]
  simp only [mul_sub, mul_one, sum_sub_distrib, simple, mul_ite,
    mul_zero, sum_ite_eq', mem_univ, ite_true, ht, ht', one_mul]
  field_simp
  rw [Real.sq_sqrt (by positivity)]
  ring

private def piece (K : Type) [Field K] [Fintype K] [DecidableEq K]
    (i j : Fin 3) : ChartMat K :=
  Matrix.of fun z x => anchor i j x z / (4 * Real.sqrt (Fintype.card K))

private lemma permV (hq : Fintype.card K % 4 = 1) (σ : Equiv.Perm (Fin 3))
    (x : T) : vertexV K (permLocal hq σ x) = vertexV K x := by
  have h := quartetV_perm_invariance hq σ
    (show (refMark (K := K) 0 = none ∨ _) from .inl rfl)
    (b := refMark 1) (c := refMark 2) (d := some x.val)
    (.inr (.inl rfl)) (.inr (.inr (.inl rfl))) (.inr (.inr (.inr ⟨x, rfl⟩)))
  simp only [pgl2Act_permPGL, permLocal_spec hq] at h
  refine Eq.trans ?_ h
  unfold vertexV quartetV
  congr 1
  refine sum_congr rfl fun z _ => ?_
  have he := Equiv.prod_comp σ (fun i => projConfR K (refMark i) z)
  rw [Fin.prod_univ_three, Fin.prod_univ_three] at he
  rw [he]
  rfl

private lemma piecePerm (hq : Fintype.card K % 4 = 1) (p s : Centered)
    (σ : Equiv.Perm (Fin 3)) :
    normTrace (D K p * L * D K s * (L * piece K (σ 0) (σ 1))) =
      normTrace (D K p * L * D K s * (L * piece K 0 1)) := by
  let e := Equiv.ofBijective (permLocal hq σ)
    (Finite.injective_iff_bijective.mp (Row5FiniteFieldChart.permLocal_injective hq σ))
  have hl (x y : T) : L (e x) (e y) = L x y := by
    simp only [localX, of_apply, projU, Matrix.smul_apply, e, Equiv.ofBijective_apply,
      edge_perm hq]
  symm
  simp only [normTrace, Matrix.trace, diag_apply, D]
  refine congrArg (fun t : ℝ => t / Fintype.card T) ?_
  refine Fintype.sum_equiv e _ _ fun x => ?_
  conv_lhs => rw [Matrix.mul_apply]
  conv_rhs => rw [Matrix.mul_apply]
  refine Fintype.sum_equiv e _ _ fun y => ?_
  rw [mul_diagonal, mul_diagonal, diagonal_mul, diagonal_mul, Matrix.mul_apply,
    Matrix.mul_apply, mul_sum, mul_sum]
  refine Fintype.sum_equiv e _ _ fun z => ?_
  rw [hl, hl]
  simp only [piece, of_apply, e, Equiv.ofBijective_apply, permV hq,
    Row12SignedPairCancellationPush.rotate hq]

private lemma pieceEntry (hq : Fintype.card K % 4 = 1) (z x : T) :
    piece K 0 1 z x = V (z.val / x.val) / (4 * R) := by
  rw [piece, of_apply, (anchors hq x z).1]

private lemma pieceDiag (hq : Fintype.card K % 4 = 1) (i j : Fin 3)
    (σ : Equiv.Perm (Fin 3)) (hi : σ 0 = i) (hj : σ 1 = j) (x : T) :
    piece K i j x x = -1 / (4 * Q) := by
  let _ : Fact (ringChar K ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hq⟩
  obtain ⟨y, rfl⟩ := (Finite.injective_iff_bijective.mp
    (Row5FiniteFieldChart.permLocal_injective hq σ)).2 x
  rw [← hi, ← hj, piece, of_apply, Row12SignedPairCancellationPush.rotate hq,
    (anchors hq y y).1, div_self (nz (ptReg y).2), Paley.Arithmetic.AppendixASheaf.legendreV_one]
  rw [div_div, mul_left_comm, Real.mul_self_sqrt (by positivity)]

private lemma piecesEq (hq : Fintype.card K % 4 = 1) :
    B = piece K 0 1 + piece K 0 2 + piece K 1 2 + (3 / (4 * Q)) • (1 : ChartMat K) := by
  ext z x
  rw [show B z x = B x z from congrFun (congrFun (opB0_isSymm hq).eq x) z]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases h : x = z
  · subst z
    rw [pieceDiag hq 0 1 1 rfl rfl, pieceDiag hq 0 2 (Equiv.swap 1 2) (by decide) (by decide),
      pieceDiag hq 1 2 (Equiv.swap 0 1 * Equiv.swap 1 2) (by decide) (by decide)]
    simp only [opB0, of_apply, ite_true]
    ring
  simp only [opB0, of_apply, ite_eq_right h, ite_eq_right (Ne.symm h), piece, anchor, refMark]
  ring

/-- Only the fluctuation of the chart indicator remains in this kernel. -/
def cubicKernel (K : Type) [Field K] [Fintype K] [DecidableEq K] : ChartMat K :=
  Matrix.of fun y x => (∑ z : K, (if z ∈ localSet K then (3 : ℝ) else -1) *
    ch (y.val - z) * legendreV K (z / x.val)) / (16 * Fintype.card K)

private lemma pieceProduct (hq : Fintype.card K % 4 = 1) :
    L * piece K 0 1 = cubicKernel K + (1 / 16 : ℝ) • L + (1 / (16 * Q * R)) • J := by
  ext y x
  let f := fun z : K => χ (y.val - z) * V (z / x.val)
  have he : ∑ z : K, (if z ∈ T then (3 : ℝ) else -1) * χ (y.val - z) * V (z / x.val) =
      4 * ∑ z ∈ T, f z - (R * χ (y.val - x.val) + 1 / R) := by
    have ef : ∑ z ∈ T, f z = ∑ z, if z ∈ T then f z else 0 := by
      rw [← sum_filter]; simp
    rw [← sum_legendre_ratio hq x y, ef, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun z _ => ?_
    unfold f
    split <;> ring
  have hl : (L * piece K 0 1) y x = (∑ z ∈ T, f z) / (4 * Q) := by
    rw [Matrix.mul_apply, ← sum_coe_sort T, sum_div]
    refine sum_congr rfl fun z _ => ?_
    rw [localEntry hq, pieceEntry hq, div_mul_div_comm, mul_left_comm R,
      Real.mul_self_sqrt (by positivity)]
  rw [hl, Matrix.add_apply, Matrix.add_apply, cubicKernel, of_apply, he, Matrix.smul_apply,
    Matrix.smul_apply, smul_eq_mul, smul_eq_mul, localEntry hq, ChartToOpenPathComparison.chartOnes,
    of_apply]
  field_simp
  rw [Real.sq_sqrt (by positivity)]
  ring

/-- Before taking a trace, all three ratios occur in the open path from y to x. -/
theorem localX_mul_opB0_entry (hq : Fintype.card K % 4 = 1) (y x : T) :
    (L * B) y x = (∑ z ∈ univ.erase x, χ (y.val - z.val) *
      (V (z.val / x.val) + V ((1 - z.val) / (1 - x.val)) +
        V ((z.val / x.val) / ((1 - z.val) / (1 - x.val))))) / (4 * Q) := by
  rw [Matrix.mul_apply, ← add_sum_erase _ _ (mem_univ x),
    show B x x = 0 by simp [opB0], mul_zero, zero_add, sum_div]
  refine sum_congr rfl fun z hz => ?_
  rw [localEntry hq, show B z x = B x z from congrFun (congrFun (opB0_isSymm hq).eq x) z,
    opB0_ratios hq x z (mem_erase.mp hz).1.symm]
  rw [div_mul_eq_mul_div 1, one_mul, div_mul_div_comm, mul_left_comm R,
    Real.mul_self_sqrt (by positivity)]

/-- The single correlation left by the three equivalent choices of anchors. -/
def cubicResidual (K : Type) [Field K] [Fintype K] [DecidableEq K] (p s : Centered) :=
  3 * normTrace (D K p * localX K * D K s * cubicKernel K)

theorem cubicResidual_sum (hq : Fintype.card K % 4 = 1) (p s : Centered) :
    cubicResidual K p s = 3 * (∑ x : T, ∑ y : T, ∑ z : K,
      p.val.eval (V x.val) * s.val.eval (V y.val) * χ (x.val - y.val) *
        (if z ∈ T then (3 : ℝ) else -1) * χ (y.val - z) * V (z / x.val)) /
          (16 * Q * R * Fintype.card T) := by
  rw [cubicResidual, normTrace, Matrix.trace]
  simp only [← mul_div_assoc, div_mul_eq_div_div, sum_div, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [diag_apply, Matrix.mul_apply, mul_sum, sum_div]
  refine sum_congr rfl fun y _ => ?_
  rw [D, D, mul_diagonal, diagonal_mul, localEntry hq, cubicKernel, of_apply,
    vertexV_eq_legendreV hq, vertexV_eq_legendreV hq]
  simp only [sum_div, mul_sum]
  exact sum_congr rfl fun z _ => by ring

theorem cubicTrace_eq_residual (hq : Fintype.card K % 4 = 1) (p s : Centered) :
    cubicTrace K p s = cubicResidual K p s +
      7 / 16 * normTrace (D K p * L * D K s * L) +
      3 / (16 * Q * R) * normTrace (D K p * L * D K s * J) -
      3 / (2 * Q) * normTrace (D K p * L * D K s * L * J) := by
  have perm (i j : Fin 3) (σ : Equiv.Perm (Fin 3)) (hi : σ 0 = i) (hj : σ 1 = j) :
      normTrace (D K p * L * D K s * (L * piece K i j)) =
        normTrace (D K p * L * D K s * (L * piece K 0 1)) := by
    rw [← hi, ← hj]
    exact piecePerm hq p s σ
  rw [cubicTrace_eq hq, piecesEq hq]
  simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, normTrace_add', normTrace_smul']
  rw [perm 0 2 (Equiv.swap 1 2) (by decide) (by decide),
    perm 1 2 (Equiv.swap 0 1 * Equiv.swap 1 2) (by decide) (by decide), pieceProduct hq]
  simp only [Matrix.mul_add, Matrix.mul_smul, normTrace_add', normTrace_smul', cubicResidual]
  ring

theorem abs_cubic_sub_residual_le (hq : Fintype.card K % 4 = 1)
    (h13 : 13 ≤ Fintype.card K) (i j : ℕ) :
    |cubicTrace K (centeredCheb i) (centeredCheb j) -
      cubicResidual K (centeredCheb i) (centeredCheb j)| ≤
      8 * (i + 2 : ℝ) * (j + 2 : ℝ) / Q := by
  let p := centeredCheb i
  let s := centeredCheb j
  have hd (r : Centered) : matOpNormLe (D K r) (markMax r) :=
    matOpNormLe_diagonal (markNonneg r) (markBound hq r)
  have hp := mul_le_mul (markMax_centeredCheb_le i) (markMax_centeredCheb_le j)
    (mm _) (by positivity)
  have ha : |normTrace (D K p * L * D K s * J)| ≤ (i + 2 : ℝ) * (j + 2 : ℝ) := by
    refine le_trans ?_ hp
    simpa only [mul_one] using onesTrace hq h13
      (matOpNormLe_mul (matOpNormLe_mul (hd p) (matOpNormLe_localX hq)) (hd s))
  have hs : 1 ≤ R := by
    rw [Real.le_sqrt (by norm_num) (by positivity), one_pow]
    exact_mod_cast Fintype.card_pos (α := K)
  have hc : |3 / (16 * Q * R)| ≤ 3 / (16 * Q) := by
    rw [abs_of_pos (by positivity : 0 < 3 / (16 * Q * R))]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (le_mul_of_one_le_right (by positivity) hs)
  rw [cubicTrace_eq_residual hq, sub_right_comm, add_sub_right_comm, add_sub_cancel_left]
  refine le_trans (b := 7 / 16 * (14 * (i + 2 : ℝ) * (j + 2 : ℝ) / Q) +
    3 / (16 * Q) * ((i + 2 : ℝ) * (j + 2 : ℝ)) +
    3 / (2 * Q) * ((i + 2 : ℝ) * (j + 2 : ℝ)))
    ((abs_sub ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add ?_ ?_)) ?_)) ?_
  · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 7 / 16)]
    exact mul_le_mul_of_nonneg_left (abs_twoVertex_cheb_le hq h13 i j) (by positivity)
  · rw [abs_mul]
    exact mul_le_mul hc ha (abs_nonneg _) (by positivity)
  · rw [abs_mul, abs_of_pos (by positivity : 0 < 3 / (2 * Q))]
    exact mul_le_mul_of_nonneg_left ((abs_cubic_rank_le hq h13 p s).trans hp) (by positivity)
  field_simp
  nlinarith

theorem abs_leftEdge_zero_cheb_sub_le (hq : Fintype.card K % 4 = 1)
    (h13 : 13 ≤ Fintype.card K) (i j : ℕ) :
    |evaluate K (.leftEdge 0 (centeredCheb i) (centeredCheb j)) -
      cubicTrace K (centeredCheb i) (centeredCheb j)| ≤ 5 * (i + 2 : ℝ) * (j + 2 : ℝ) / Q := by
  rw [abs_sub_comm]
  simpa only [evaluate, sandwich, show opBb K 0 = B by simp [opBb], Matrix.mul_assoc] using
    abs_cubic_cheb_sub_le hq h13 i j

theorem abs_signedRemainder_le (hq : Fintype.card K % 4 = 1) (h13 : 13 ≤ Fintype.card K)
    (s : Centered) : |signedRemainder K s| ≤ 115 * markMax s / R := by
  have subTrace (A M : ChartMat K) : normTrace (A - M) = normTrace A - normTrace M := by
    rw [normTrace, trace_sub, sub_div]; rfl
  have hz : normTrace (D K s * opBb K 1) = 0 := by
    simpa only [D_one, Matrix.mul_one] using trace_DBD (K := K) 1 s 1
  have he : signedRemainder K s = evaluate K (.bothEdges 1 s) -
      (evaluate K (.singleMarkPair 1 0 s) -
        3 / (2 * Q) * normTrace (D K s * opB1 K * J)) := by
    rw [bothEdges_trace, signedRemainder, ← show opBb K 1 = opB1 K by simp [opBb],
      Matrix.sub_mul, Matrix.mul_sub, subTrace, evaluate, show opBb K 0 = B by simp [opBb]]
    simp only [opB0_eq_localX_sq hq, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one,
      normTrace_add', normTrace_smul', hz, mul_zero, add_zero, add_sub_cancel_right,
      Matrix.mul_assoc]
  have hu := Row12SingleMarkPairCancellationPush.abs_singleMarkPair_le hq h13 1 0 s
  norm_num [Row12SingleMarkPairCancellationPush.singleMarkPairCost, crossWeight, sameWeight] at hu
  have hd : matOpNormLe (D K s) (markMax s) :=
    matOpNormLe_diagonal (markNonneg s) (markBound hq s)
  have hj := onesTrace hq h13 (matOpNormLe_mul hd (matOpNormLe_opB1_mellin hq))
  rw [he]
  refine (abs_sub ..).trans ((add_le_add (abs_bothEdges_one_le hq h13 s)
    ((abs_sub ..).trans (add_le_add hu (le_of_eq_of_le (abs_mul ..)
      (mul_le_mul_of_nonneg_left hj (abs_nonneg _)))))).trans ?_)
  have hr : R ≤ Q := by
    have : 1 ≤ Q := by exact_mod_cast Fintype.card_pos (α := K)
    exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  rw [abs_of_pos (by positivity : 0 < 3 / (2 * Q))]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hr (markNonneg s),
    mul_nonneg (markNonneg s) (show 0 ≤ Q by positivity)]

theorem abs_signedRemainder_cheb_le (hq : Fintype.card K % 4 = 1)
    (h13 : 13 ≤ Fintype.card K) (i : ℕ) :
    |signedRemainder K (centeredCheb i)| ≤ 115 * (i + 2 : ℝ) / R := by
  refine (abs_signedRemainder_le hq h13 _).trans ?_
  gcongr
  exact markMax_centeredCheb_le i

section Limits

variable (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]

theorem tendsto_bothEdges_one (hq : ∀ n, Fintype.card (F n) % 4 = 1)
    (hgrow : Tendsto (fun n => Fintype.card (F n)) atTop atTop) (s : Centered) :
    Vanishes F (.bothEdges 1 s) := by
  have ht : Tendsto (fun n => Real.sqrt (Fintype.card (F n))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hgrow)
  refine squeeze_zero_norm' ?_ (ht.const_div_atTop (90 * markMax s))
  filter_upwards [hgrow.eventually (eventually_ge_atTop 13)] with n hn
  rw [Real.norm_eq_abs]
  exact abs_bothEdges_one_le (hq n) hn s

theorem tendsto_signedRemainder (hq : ∀ n, Fintype.card (F n) % 4 = 1)
    (hgrow : Tendsto (fun n => Fintype.card (F n)) atTop atTop) (s : Centered) :
    Tendsto (fun n => signedRemainder (F n) s) atTop (𝓝 0) :=
  (tendsto_bothEdges_one_iff F hq hgrow s).mp (tendsto_bothEdges_one F hq hgrow s)

theorem tendsto_cubic_iff_residual (hq : ∀ n, Fintype.card (F n) % 4 = 1)
    (hgrow : Tendsto (fun n => Fintype.card (F n)) atTop atTop) (i j : ℕ) :
    Tendsto (fun n => cubicTrace (F n) (centeredCheb i) (centeredCheb j)) atTop (𝓝 0) ↔
      Tendsto (fun n => cubicResidual (F n) (centeredCheb i) (centeredCheb j)) atTop (𝓝 0) := by
  let p := centeredCheb i
  let s := centeredCheb j
  have ht : Tendsto (fun n => (Fintype.card (F n) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hgrow
  have hd : Tendsto (fun n => cubicTrace (F n) p s - cubicResidual (F n) p s) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (ht.const_div_atTop (8 * (i + 2 : ℝ) * (j + 2 : ℝ)))
    filter_upwards [hgrow.eventually (eventually_ge_atTop 13)] with n hn
    rw [Real.norm_eq_abs]
    exact abs_cubic_sub_residual_le (hq n) hn i j
  constructor
  · intro h
    simpa only [p, s, sub_sub_cancel, sub_zero] using h.sub hd
  · intro h
    simpa only [p, s, sub_add_cancel, add_zero] using hd.add h

/-- Six families remain. The cubic test only needs ordered indices. -/
structure PostWave62CCancellation : Prop where
  cubic : ∀ i j, i ≤ j → Tendsto
    (fun n => cubicResidual (F n) (centeredCheb i) (centeredCheb j)) atTop (𝓝 0)
  leftEdgeOne : ∀ i j, Vanishes F (.leftEdge 1 (centeredCheb i) (centeredCheb j))
  quadThree : ∀ i j k, Tendsto (fun n =>
    quadThree (F n) (centeredCheb i) (centeredCheb j) (centeredCheb k)) atTop (𝓝 0)
  markedTwoOne : ∀ i j k,
    Vanishes F (.markedTwo 1 (centeredCheb i) (centeredCheb j) (centeredCheb k))
  triangle : ∀ i j k,
    Vanishes F (.triangle (centeredCheb i) (centeredCheb j) (centeredCheb k))
  four : ∀ i j k l,
    Vanishes F (.four (centeredCheb i) (centeredCheb j) (centeredCheb k) (centeredCheb l))

theorem postWave62CCancellation_iff (hq : ∀ n, Fintype.card (F n) % 4 = 1)
    (hgrow : Tendsto (fun n => Fintype.card (F n)) atTop atTop) :
    PostWave62CCancellation F ↔ ChebyshevBasisCancellation F := by
  constructor
  · intro h
    refine ⟨fun i => tendsto_bothEdges_one F hq hgrow (centeredCheb i), ?_,
      h.leftEdgeOne, h.quadThree,
      h.markedTwoOne, h.triangle, h.four⟩
    intro i j
    rcases le_total i j with hij | hji
    · exact (tendsto_cubic_iff_residual F hq hgrow i j).mpr (h.cubic i j hij)
    refine ((tendsto_cubic_iff_residual F hq hgrow j i).mpr (h.cubic j i hji)).congr' ?_
    exact Eventually.of_forall fun n => cubicTrace_comm (hq n) _ _
  intro h
  exact ⟨fun i j _ => (tendsto_cubic_iff_residual F hq hgrow i j).mp (h.cubic i j),
    h.leftEdgeOne, h.quadThree, h.markedTwoOne, h.triangle, h.four⟩

theorem cancellation_of_postWave62CCancellation (hq : ∀ n, Fintype.card (F n) % 4 = 1)
    (hgrow : Tendsto (fun n => Fintype.card (F n)) atTop atTop)
    (h : PostWave62CCancellation F) : Cancellation F :=
  cancellation_of_chebyshevBasisCancellation F hq hgrow
    ((postWave62CCancellation_iff F hq hgrow).mp h)

theorem centered_limsup_of_postWave62CCancellation (hq : ∀ n, Fintype.card (F n) % 4 = 1)
    (hgrow : Tendsto (fun n => Fintype.card (F n)) atTop atTop)
    (h : PostWave62CCancellation F) (b : ℝ) :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ (G : ChebMat4) (δ : ℝ), 0 ≤ δ → δ ≤ 1 → Approximates G δ →
      (∀ i j, G i j = G j i) →
      limsup (fun n => |normTrace (chartCompressed (K := F n) chartShift b ^ 2) -
        (knownSquare G + centeredCorrection b G)|) atTop ≤ 2 * r * (64 * δ) :=
  centered_limsup_of_chebyshevBasisCancellation F hq hgrow
    ((postWave62CCancellation_iff F hq hgrow).mp h) b

end Limits

end Paley.FreeProb.Row12SignedBoundaryCommutatorPush

end
