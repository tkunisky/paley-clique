/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.FreeProb.Row12CubicChartTrace
import all Paley.FreeProb.Row12CubicChartTrace
import all Paley.FreeProb.Row12AndRows911BulkMoments
import all Paley.Spectral.OutlierBound
import all Paley.Arithmetic.NecklaceSealingComplete
import Mathlib.Tactic

/-!
# Sector tails and rooted moments of the chart

The adverse spectrum of A lies below zero. The positive shift is therefore applied
to -A. All sector traces use the dimension of the entire chart. A diagonal weight
in the eigenbasis handles multiplicities without choosing a simultaneous basis.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.FreeProb.Rows9And11And12HigherMomentTailPush

open Paley.Spectral Paley.Quartet Paley.Tree Matrix Filter Topology Finset
open Row12SpectralTailAndAnchorBridge CliqueFrameArithmeticBridge
open Rows9And11And12OutlierSectorBridge Row12AndRows911BulkMomentsPush
open Row12CubicChartTracePush Row12GrowingShiftedMomentsBridge
open Row12SecondMomentPush Row12FromOpenWordBridge ChartToOpenPathComparison
open Row12ChebyshevBasisAndMarkedTwoReductionPush Row10AndRow7OpenWordBridge
open FiveFaceCliqueBridge TwoCopiesRowLimitBridge Row12TwoCopyOperatorBridge
open Row12IndependentMarkBridge Row12DistinctTripleRepair

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
local notation "Q" => (Fintype.card K : ℝ)
local notation "T" => localSet K
local notation "N" => (Fintype.card (localSet K) : ℝ)

inductive Sector
  | trivial
  | sign
  | standard

def proj (K : Type) [Field K] [Fintype K] [DecidableEq K] : Sector → ChartMat K
  | .trivial => trivialSector K
  | .sign => signProj K
  | .standard => standardSector K

def sector (j : Sector) : Family := fun q => proj (ZMod q) j

private theorem symmetric (j : Sector) : (proj K j).IsSymm := by
  cases j
  · exact trivialSector_isSymm K
  · exact signProj_isSymm
  · exact standard_isSymm K

private theorem project (hq : Fintype.card K % 4 = 1) (j : Sector) :
    proj K j * proj K j = proj K j := by
  cases j
  · exact trivialSector_projection hq
  · exact signProj_mul_self hq
  · exact standard_projection hq

private theorem comm {A : ChartMat K} (h : Equivariant A) (j : Sector) :
    Commute (proj K j) A := by
  cases j
  · exact h.projections.1
  · exact h.projections.2.1
  · exact h.projections.2.2

variable {A : ChartMat K}

/-- The mass of each eigenvector in the sector. -/
def share (ha : A.IsHermitian) (j : Sector) (i : T) : ℝ :=
  (ha.eigenvectorUnitary.valᴴ * proj K j * ha.eigenvectorUnitary.val) i i

theorem share_mem (hq : Fintype.card K % 4 = 1) (ha : A.IsHermitian)
    (j : Sector) (i : T) : share ha j i ∈ Set.Icc (0 : ℝ) 1 := by
  let U := ha.eigenvectorUnitary.val
  let P := proj K j
  have hp : Pᴴ = P := isHermitian_iff_isSymm.mpr (symmetric j)
  have hpp : P * P = P := project hq j
  have hu : Uᴴ * U = 1 := ha.eigenvectorUnitary.property.1
  have h₁ := (posSemidef_conjTranspose_mul_self (P * U)).diag_nonneg (i := i)
  have h₂ := (posSemidef_conjTranspose_mul_self ((1 - P) * U)).diag_nonneg (i := i)
  rw [conjTranspose_mul, hp, Matrix.mul_assoc, ← Matrix.mul_assoc P, hpp,
    ← Matrix.mul_assoc] at h₁
  rw [conjTranspose_mul, conjTranspose_sub, conjTranspose_one, hp, Matrix.mul_assoc,
    ← Matrix.mul_assoc (1 - P), show (1 - P) * (1 - P) = 1 - P by
      rw [sub_mul, one_mul, mul_sub, mul_one, hpp, sub_self, sub_zero],
    sub_mul, one_mul, Matrix.mul_sub, hu, ← Matrix.mul_assoc, Matrix.sub_apply,
    Matrix.one_apply_eq, sub_nonneg] at h₂
  exact ⟨h₁, h₂⟩

theorem sector_trace (ha : A.IsHermitian) (j : Sector) (f : ℝ → ℝ) :
    normTrace (proj K j * specFun ha f) =
      (∑ i, share ha j i * f (ha.eigenvalues i)) / N := by
  rw [normTrace, specFun, Unitary.conjStarAlgAut_apply, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, trace_mul_cycle, ← Matrix.mul_assoc]
  simp only [share, Matrix.trace, Matrix.diag_apply, mul_diagonal, Function.comp_apply,
    star_eq_conjTranspose]

theorem tail_sum (hq : Fintype.card K % 4 = 1) (h : Equivariant A)
    (ha : A.IsHermitian) (j : Sector) (ε : ℝ) :
    sectorMass (proj K j) ha ε =
      (∑ i, share ha j i * tailFun ε (ha.eigenvalues i) ^ 2) / N := by
  rw [sectorMass, tailPart, proj_pow (project hq j) (comm (h.spectral ha _) j) 1,
    ← specFun_pow, sector_trace]
  rfl

/-- The shift here is M I + (-A). The exponent need not be even. -/
theorem shifted_sum (hq : Fintype.card K % 4 = 1) (h : Equivariant A)
    (ha : A.IsHermitian) (j : Sector) (M : ℝ) {k : ℕ} (hk : 0 < k) :
    normTrace ((proj K j * (M • 1 + -A)) ^ k) =
      (∑ i, share ha j i * (M - ha.eigenvalues i) ^ k) / N := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have he : M • 1 + -A = specFun ha ((fun _ => M) + -id) := by
    rw [specFun_add, specFun_neg, specFun_const, specFun_id]
  rw [he, proj_pow (project hq j) (comm (h.spectral ha _) j), ← specFun_pow, sector_trace]
  rfl

/-- The envelope is only charged off s. An exceptional eigenvector costs at most
B² divided by the dimension, even if its shifted power is very large. -/
theorem sector_envelope (hq : Fintype.card K % 4 = 1) (h : Equivariant A)
    (ha : A.IsHermitian) (j : Sector) (ε B : ℝ) (s : Finset T) (f : ℝ → ℝ)
    (hb : ∀ i ∈ s, tailFun ε (ha.eigenvalues i) ^ 2 ≤ B ^ 2)
    (hf : ∀ i ∉ s, tailFun ε (ha.eigenvalues i) ^ 2 ≤ f (ha.eigenvalues i)) :
    sectorMass (proj K j) ha ε ≤
      (∑ i ∈ sᶜ, share ha j i * f (ha.eigenvalues i)) / N + s.card * B ^ 2 / N := by
  rw [tail_sum hq h ha, ← add_div, ← sum_compl_add_sum s]
  refine div_le_div_of_nonneg_right (add_le_add (sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_left (hf i (mem_compl.mp hi)) (share_mem hq ha j i).1) ?_)
      (by positivity)
  simpa using sum_le_sum (s := s) (fun i hi =>
    (mul_le_of_le_one_left (sq_nonneg _) (share_mem hq ha j i).2).trans (hb i hi))

section Families

/-- A polynomial may depend on the field and the cutoff. Its normalized cost
on the retained spectrum must be little-o of the reciprocal logarithm. -/
def Envelopes (A : Family) (j : Sector) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (m : ℕ) (B : ℝ), ∀ δ : ℝ, 0 < δ →
    ∀ᶠ q in atTop, ∀ [Fact q.Prime], q % 4 = 1 →
      ∃ ha : (A q).IsHermitian, ∃ (s : Finset (localSet (ZMod q))) (f : Polynomial ℝ),
        s.card ≤ m ∧ (∀ i ∈ s, tailFun ε (ha.eigenvalues i) ^ 2 ≤ B ^ 2) ∧
        (∀ i ∉ s, tailFun ε (ha.eigenvalues i) ^ 2 ≤ f.eval (ha.eigenvalues i)) ∧
        Real.log q * ((∑ i ∈ sᶜ, share ha j i * f.eval (ha.eigenvalues i)) /
          Fintype.card (localSet (ZMod q))) ≤ δ

def Symmetry (A : Family) := ∀ q [Fact q.Prime], q % 4 = 1 → Equivariant (A q)

variable {A : Family} {j : Sector}

theorem tailOn_of_envelopes (h : Symmetry A) (he : Envelopes A j) :
    TailOn A (sector j) := by
  intro ε hε δ hδ
  obtain ⟨m, B, hm⟩ := he ε hε
  have ht : Tendsto (fun q : ℕ => Real.log q / (q : ℝ) * (8 * (m : ℝ) * B ^ 2))
      atTop (𝓝 0) := by
    simpa using (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).mul_const (8 * (m : ℝ) * B ^ 2)
  filter_upwards [hm _ (half_pos hδ), eventually_ge_atTop 10,
    ht.eventually (ge_mem_nhds (half_pos hδ))] with q hq hn hd
  intro inst h4
  obtain ⟨ha, s, f, hs, hb, hf, hcost⟩ := hq h4
  have hq' := Row5SineDiagonalization.card_zmod_mod_four q h4
  let n := Fintype.card (localSet (ZMod q))
  have hnq : q ≤ 8 * n := by
    have hi := four_mul_card_localSet hq'
    rw [ZMod.card] at hi
    unfold n
    rw [Fintype.card_coe]
    omega
  have hn0 : 0 < n := by omega
  have hl := Real.log_nonneg (show (1 : ℝ) ≤ q by exact_mod_cast (by omega : 1 ≤ q))
  refine ⟨ha, (mul_le_mul_of_nonneg_left
    (sector_envelope hq' (h q h4) ha j ε B s (fun x => f.eval x) hb hf) hl).trans ?_⟩
  rw [mul_add, ← add_halves δ]
  refine add_le_add hcost (le_trans ?_ hd)
  have hi : (n : ℝ)⁻¹ ≤ 8 / (q : ℝ) := by
    rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast hnq
  rw [div_eq_mul_inv]
  calc
    _ ≤ Real.log q * (m * B ^ 2 * (8 / (q : ℝ))) := by gcongr
    _ = _ := by ring

/-- The degree is exactly the ceiling of K log log q. The geometric term
dominates the frame loss when K is at least 2 / (-log r). -/
def orderAt (K : ℝ) (q : ℕ) := llExp K q

private theorem decay {r L K η : ℝ} (hr : 0 < r) (hr' : r < 1)
    (hL : 1 ≤ L) (hK : 2 / -Real.log r ≤ K) (hη : 0 < η) :
    ∀ᶠ q : ℕ in atTop, 2 ≤ orderAt K q ∧
      Real.log q * (r ^ orderAt K q + L ^ orderAt K q / Real.sqrt q) ≤ η := by
  have hn : Real.log r < 0 := Real.log_neg hr hr'
  have hk : 0 < K := lt_of_lt_of_le (div_pos two_pos (neg_pos.mpr hn)) hK
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have hl := Real.tendsto_log_atTop.comp ht
  have hll := Real.tendsto_log_atTop.comp hl
  let s := 1 + 2 * Real.log L * K
  have hu := (isLittleO_log_rpow_rpow_atTop s
    (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
  have hd := (hu.comp ht).const_mul (L ^ 2)
  rw [mul_zero] at hd
  filter_upwards [hl.eventually (eventually_gt_atTop 1),
    hl.eventually (eventually_ge_atTop (2 / η)),
    hll.eventually (eventually_ge_atTop (2 / K)), eventually_gt_atTop 0,
    hd.eventually (ge_mem_nhds (half_pos hη))] with q hx hy hz hq hd'
  change 1 < Real.log q at hx
  change 2 / η ≤ Real.log q at hy
  change 2 / K ≤ Real.log (Real.log q) at hz
  have hl0 : 0 < Real.log q := by linarith
  have hu0 := Real.log_pos hx
  let k := orderAt K q
  have hceil : K * Real.log (Real.log q) ≤ k := Nat.le_ceil _
  have hk2 : (2 : ℝ) ≤ k := ((div_le_iff₀' hk).mp hz).trans hceil
  refine ⟨by exact_mod_cast hk2, ?_⟩
  have hg : r ^ k ≤ (Real.log q)⁻¹ ^ 2 := by
    have h₀ := (mul_le_mul_of_nonneg_right hK hu0.le).trans hceil
    have he := mul_le_mul_of_nonpos_right h₀ hn.le
    rw [pow_eq_exp_mul_log hr]
    refine (Real.exp_le_exp.mpr he).trans_eq ?_
    rw [show 2 / -Real.log r * Real.log (Real.log q) * Real.log r =
      -Real.log (Real.log q) + -Real.log (Real.log q) by field_simp [hn.ne]; ring,
      Real.exp_add, Real.exp_neg, Real.exp_log hl0, sq]
  have h₁ : Real.log q * r ^ k ≤ η / 2 := by
    refine (mul_le_mul_of_nonneg_left hg hl0.le).trans ?_
    rw [show Real.log q * (Real.log q)⁻¹ ^ 2 = (Real.log q)⁻¹ by field_simp,
      inv_le_comm₀ hl0 (by positivity), show (η / 2)⁻¹ = 2 / η by field_simp]
    exact hy
  have h₂ : Real.log q * (L ^ k / Real.sqrt q) ≤ η / 2 := by
    have he := (pow_le_pow_right₀ hL (show k ≤ 2 * k by omega)).trans
      (pow_llExp_le_rpow hL hk.le hx)
    refine le_trans ?_ hd'
    calc
      _ ≤ Real.log q * (L ^ 2 * Real.log q ^ (2 * Real.log L * K) / Real.sqrt q) := by
        gcongr
      _ = L ^ 2 * (Real.log q ^ s / (q : ℝ) ^ (1 / (2 : ℝ))) := by
        rw [show s = 1 + 2 * Real.log L * K from rfl, Real.rpow_add hl0,
          Real.rpow_one, ← Real.sqrt_eq_rpow]
        ring
  rw [mul_add, ← add_halves η]
  exact add_le_add h₁ h₂

/-- Omit at most m bounded exceptions before taking the sector moment.
The retained spectrum is bounded above by the shift to allow odd degrees. -/
def Moments (A : Family) (j : Sector) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (M r L K B : ℝ) (m : ℕ), 0 ≤ M ∧ 0 < r ∧ r < 1 ∧
    1 ≤ L ∧ 2 / -Real.log r ≤ K ∧
    ∀ᶠ q in atTop, ∀ [Fact q.Prime], q % 4 = 1 →
      ∃ ha : (A q).IsHermitian, ∃ s : Finset (localSet (ZMod q)), s.card ≤ m ∧
        (∀ i ∈ s, tailFun ε (ha.eigenvalues i) ^ 2 ≤ B ^ 2) ∧
        (∀ i ∉ s, ha.eigenvalues i ≤ M) ∧
        let k := orderAt K q
        (∑ i ∈ sᶜ, share ha j i * (M - ha.eigenvalues i) ^ k) /
          Fintype.card (localSet (ZMod q)) ≤ (M + ε) ^ k * (r ^ k + L ^ k / Real.sqrt q)

/-- Direct trace test without removing any eigenvectors. -/
def Shifted (A : Family) (j : Sector) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M r L K : ℝ, 0 ≤ M ∧ 0 < r ∧ r < 1 ∧
    1 ≤ L ∧ 2 / -Real.log r ≤ K ∧
    ∀ᶠ q in atTop, ∀ [Fact q.Prime], q % 4 = 1 →
      ∃ ha : (A q).IsHermitian, (∀ i, ha.eigenvalues i ≤ M) ∧
        let k := orderAt K q
        normTrace ((sector j q * (M • 1 + -(A q))) ^ k) ≤
          (M + ε) ^ k * (r ^ k + L ^ k / Real.sqrt q)

/-- The same test with an additive shift. Here M is nonpositive because
the tail lies to the left. Absolute values cover odd degrees as well. -/
def AdditiveMoments (A : Family) (j : Sector) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M r L K : ℝ, M ≤ 0 ∧ 0 < r ∧ r < 1 ∧
    1 ≤ L ∧ 2 / -Real.log r ≤ K ∧
    ∀ᶠ q in atTop, ∀ [Fact q.Prime], q % 4 = 1 →
      ∃ ha : (A q).IsHermitian, (∀ i, ha.eigenvalues i ≤ -M) ∧
        let k := orderAt K q
        |normTrace ((sector j q * (M • 1 + A q)) ^ k)| ≤
          (ε - M) ^ k * (r ^ k + L ^ k / Real.sqrt q)

theorem shifted_of_additive (h : AdditiveMoments A j) : Shifted A j := by
  intro ε hε
  obtain ⟨M, r, L, K, hM, hr, hr', hL, hK, hm⟩ := h ε hε
  refine ⟨-M, r, L, K, neg_nonneg.mpr hM, hr, hr', hL, hK, ?_⟩
  filter_upwards [hm] with q hq
  intro inst h4
  obtain ⟨ha, hu, hb⟩ := hq h4
  refine ⟨ha, hu, ?_⟩
  dsimp only at hb ⊢
  have e : -M • (1 : ChartMat (ZMod q)) + -A q = -(M • 1 + A q) := by
    rw [neg_smul, neg_add]
  rw [e, Matrix.mul_neg, ← neg_one_smul ℝ, smul_pow, normTrace_smul',
    add_comm (-M), ← sub_eq_add_neg]
  refine (le_abs_self _).trans ?_
  simpa only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] using hb

theorem moments_of_shifted (h : Symmetry A) (hs : Shifted A j) : Moments A j := by
  intro ε hε
  obtain ⟨M, r, L, K, hM, hr, hr', hL, hK, hm⟩ := hs ε hε
  refine ⟨M, r, L, K, 0, 0, hM, hr, hr', hL, hK, ?_⟩
  filter_upwards [hm, decay hr hr' hL hK zero_lt_one] with q hq hk
  intro inst h4
  obtain ⟨ha, hu, hb⟩ := hq h4
  refine ⟨ha, ∅, le_rfl, by simp, fun i _ => hu i, ?_⟩
  simp only [sector, shifted_sum (by simpa using h4) (h q h4) ha j M
    (show 0 < orderAt K q by exact lt_of_lt_of_le (by decide) hk.1)] at hb
  simpa only [compl_empty] using hb

theorem envelopes_of_moments (hm : Moments A j) : Envelopes A j := by
  intro ε hε
  obtain ⟨M, r, L, K, B, m, hM, hr, hr', hL, hK, ht⟩ := hm ε hε
  have hx : 0 < M + ε := by positivity
  refine ⟨m, B, fun δ hδ => ?_⟩
  filter_upwards [ht, decay hr hr' hL hK (show 0 < δ / (M + ε) ^ 2 by positivity),
    eventually_ge_atTop 1] with q hq hk h1
  intro inst h4
  obtain ⟨ha, s, hs, hb, hu, hv⟩ := hq h4
  let k := orderAt K q
  let z := (M + ε) ^ 2 / (M + ε) ^ k
  let f := Polynomial.C z * (Polynomial.C M - Polynomial.X) ^ k
  have eval (x : ℝ) : f.eval x = z * (M - x) ^ k := by simp [f]
  refine ⟨ha, s, f, hs, hb, ?_, ?_⟩
  · intro i hi
    rw [eval, show z = (M + ε) ^ 2 / (M + ε) ^ k from rfl, div_mul_eq_mul_div]
    apply (le_div_iff₀ (by positivity)).mpr
    obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le hk.1
    rw [show k = l + 2 by unfold k; omega]
    exact tailFun_sq_mul_le hM hε.le l (pow_nonneg (sub_nonneg.mpr (hu i hi)) _)
  · have hl := Real.log_nonneg (show (1 : ℝ) ≤ q by exact_mod_cast h1)
    have hz : 0 ≤ z := by unfold z; positivity
    simp only [eval, mul_left_comm (share ha j _) z, ← Finset.mul_sum, mul_div_assoc]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv hz) hl).trans ?_
    refine le_trans ?_ ((le_div_iff₀ (by positivity)).mp hk.2)
    change Real.log q * (z * ((M + ε) ^ k * _)) ≤ _
    unfold z
    rw [← mul_assoc _ ((M + ε) ^ k), div_mul_cancel₀ _ (by positivity)]
    exact le_of_eq (by ring)

theorem tailOn_of_moments (h : Symmetry A) (hm : Moments A j) : TailOn A (sector j) :=
  tailOn_of_envelopes h (envelopes_of_moments hm)

theorem tailOn_of_shifted (h : Symmetry A) (hs : Shifted A j) : TailOn A (sector j) :=
  tailOn_of_moments h (moments_of_shifted h hs)

theorem tailOn_of_additive (h : Symmetry A) (hm : AdditiveMoments A j) : TailOn A (sector j) :=
  tailOn_of_shifted h (shifted_of_additive hm)

/-- Each sector can use its own test, shift, rate and exceptional set. -/
def Tests (A : Family) : Prop := ∀ j, Shifted A j ∨ Moments A j ∨ Envelopes A j

theorem bulkTail_of_tests (h : Symmetry A) (ht : Tests A) : BulkTail A := by
  have one (j : Sector) : TailOn A (sector j) := by
    rcases ht j with hs | hm | he
    · exact tailOn_of_shifted h hs
    · exact tailOn_of_moments h hm
    · exact tailOn_of_envelopes h he
  exact (bulkTail_iff_sectors h).mpr ⟨one .trivial, one .sign, one .standard⟩

open WeightedInverse

theorem sandwich_bulk (p : Test) (b : ℝ) (h : Tests (negativeSandwich p b)) :
    BulkTail (negativeSandwich p b) :=
  bulkTail_of_tests (fun _ _ hq π =>
    (sandwich_equivariant (by simpa using hq) p b π).neg_right) h

theorem compressed_bulk (b : ℝ) (h : Tests (compressed b)) : BulkTail (compressed b) :=
  bulkTail_of_tests (fun _ _ hq => chart_equivariant (by simpa using hq) b) h

theorem row9 (h : Tests (negativeSandwich WeightedInverse.weighted WeightedTree.b')) :
    paleyCliqueConst < ((65785 / 100000 : ℝ) : EReal) :=
  row9_of_bulkTail (sandwich_bulk _ _ h)

theorem row11 (h : Tests (negativeSandwich semiweight Degree8.b')) :
    paleyCliqueConst < ((63299 / 100000 : ℝ) : EReal) :=
  row11_of_bulkTail (sandwich_bulk _ _ h)

theorem row12 {b : ℝ} (h : Tests (compressed b)) :
    paleyCliqueConst < ((5 / 8 : ℝ) : EReal) :=
  row12_of_bulkTail (compressed_bulk _ h)

/-- The two other numerical thresholds both follow from the semicircular test. -/
theorem thresholds (h : Tests (negativeSandwich semiweight Degree8.b')) :
    paleyCliqueConst < ((65403 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((63529 / 100000 : ℝ) : EReal) :=
  ⟨(row11 h).trans (EReal.coe_lt_coe_iff.mpr (by norm_num)),
   (row11 h).trans (EReal.coe_lt_coe_iff.mpr (by norm_num))⟩

end Families

/-! ## A weighted necklace with one distinguished vertex

Use the regular closing estimate before summing over the root. A bounded
diagonal at the root also preserves the error estimate at the three punctures.
-/

section Root

open Paley.Arithmetic (pathVec pathClosingSum mask convOp)
open Row12CenteredCycleExpansionPush
open Polynomial hiding degree monomial factor

local notation "R" => Real.sqrt Q
local notation "L" => localX K
local notation "Mat" => Matrix (Option K) (Option K) ℝ

private def stepP (K : Type) [Field K] [Fintype K] [DecidableEq K] (t : Fin 3) :=
  projU K * Matrix.diagonal (projMaskVal K t)

private def stepA (K : Type) [Field K] [Fintype K] [DecidableEq K] (t : Fin 3) :=
  affU K * affMaskDiag K t

private def steps {α : Type} [Monoid α] (f : Fin 3 → α) (u : ℕ → Fin 3) : ℕ → α
  | 0 => 1
  | n + 1 => f (u n) * steps f u n

private theorem extend_steps {α : Type} [Monoid α] (f : Fin 3 → α) (u : ℕ → Fin 3)
    (n : ℕ) (t : Fin 3) :
    steps f (Function.update u n t) (n + 1) = f t * steps f u n := by
  have he (k : ℕ) (hk : k ≤ n) : steps f (Function.update u n t) k = steps f u k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [steps, steps, Function.update_of_ne (by omega : k ≠ n), ih (by omega)]
  rw [steps, Function.update_self, he n le_rfl]

private theorem partial_path (hq : Fintype.card K % 4 = 1) (u : ℕ → Fin 3)
    {k : ℕ} (n : ℕ) (hn : n + 2 ≤ k) (x y : K) :
    steps (stepA K) u (n + 1) (some x) (some y) =
      affMaskVal K (u 0) y / R *
        pathVec (fun i : Fin k => maskFinset K (u i.val)) y n hn x := by
  induction n generalizing x with
  | zero =>
    simp only [steps, Matrix.mul_one, stepA, affMaskDiag, mul_diagonal, affU, of_apply,
      pathVec, Basic.quadraticChar_sub_comm hq y x]
    ring
  | succ n ih =>
    rw [steps, Matrix.mul_apply, Fintype.sum_option, pathVec, convOp, Finset.mul_sum,
      Finset.mul_sum]
    simp only [stepA, affMaskDiag, mul_diagonal, affU, of_apply, mul_zero, zero_mul, zero_add]
    apply sum_congr rfl
    intro t _
    rw [ih (by omega), Basic.quadraticChar_sub_comm hq t x]
    unfold mask affMaskVal
    ring

private theorem closed_path (hq : Fintype.card K % 4 = 1) (u : ℕ → Fin 3)
    (n : ℕ) (y : K) :
    steps (stepA K) u (n + 2) (some y) (some y) =
      affMaskVal K (u 0) y / Q * pathClosingSum (show 2 ≤ n + 2 by omega)
        (fun i => maskFinset K (u i.val)) y := by
  rw [steps, Matrix.mul_apply, Fintype.sum_option, pathClosingSum, Finset.mul_sum]
  simp only [stepA, affMaskDiag, mul_diagonal, affU, of_apply, mul_zero, zero_mul,
    zero_add, Nat.add_sub_cancel]
  apply sum_congr rfl
  intro t _
  rw [partial_path hq u n (le_refl (n + 2)), Basic.quadraticChar_sub_comm hq t y]
  unfold mask affMaskVal
  rw [show n + 2 - 1 = n + 1 by omega]
  have hp : 0 < R := by positivity
  field_simp
  ring_nf
  rw [Real.sq_sqrt (by positivity)]

def closeCost (n : ℕ) : ℝ := 18 * 3 ^ n

private theorem root_bound (hq : Fintype.card K % 4 = 1) (u : ℕ → Fin 3)
    (n : ℕ) (y : T) :
    |steps (stepA K) u (n + 2) (some y.val) (some y.val)| ≤ closeCost n / R := by
  have hy : y.val ∉ ({0, 1} : Finset K) := by
    have hv := (Finset.mem_filter.mp y.property).2
    simp only [mem_insert, mem_singleton, not_or]
    constructor <;> intro e <;> simp [e] at hv
  have hz (i : Fin (n + 2)) :
      (maskFinset K (u i.val)).Nonempty ∧ maskFinset K (u i.val) ⊆ {0, 1} := by
    generalize u i.val = t
    fin_cases t <;> simp [maskFinset]
  have hb := Paley.Arithmetic.NecklaceSealingComplete.regular hq {0, 1}
    (by simp : ({0, 1} : Finset K).card ≤ 2) (show 2 ≤ n + 2 by omega)
    (fun i => maskFinset K (u i.val)) y.val hy hz
  norm_num [Paley.Arithmetic.NecklaceSealingComplete.cost] at hb
  rw [closed_path hq, abs_mul, abs_div, Nat.abs_cast]
  refine (mul_le_mul (div_le_div_of_nonneg_right (abs_affMaskVal_le_one _ _) (by positivity))
    hb (abs_nonneg _) (by positivity)).trans ?_
  unfold closeCost
  have hp : 0 < R := by positivity
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hp]
  rw [one_mul, mul_assoc, Real.mul_self_sqrt (by positivity)]

private theorem step_contraction (hq : Fintype.card K % 4 = 1) (t : Fin 3) :
    IsL2Contraction (stepP K t) :=
  isL2Contraction_mul (isL2Contraction_projU hq)
    (isL2Contraction_diagonal _ (abs_projMaskVal_le_one t))

private theorem steps_contraction (hq : Fintype.card K % 4 = 1) (u : ℕ → Fin 3) (n : ℕ) :
    IsL2Contraction (steps (stepA K) u n) := by
  induction n with
  | zero => exact isL2Contraction_one
  | succ n ih =>
    refine isL2Contraction_mul (isL2Contraction_mul (isL2Contraction_affU hq) ?_) ih
    exact isL2Contraction_diagonal _ fun z => by
      cases z with
      | none => simp
      | some x => exact abs_affMaskVal_le_one (u n) x

private theorem replace_steps (hq : Fintype.card K % 4 = 1) (u : ℕ → Fin 3)
    (n : ℕ) {W : Mat} (hw : IsL2Contraction W) :
    |(W * steps (stepP K) u n).trace - (W * steps (stepA K) u n).trace| ≤ 8 * (n : ℝ) := by
  induction n generalizing W with
  | zero => simp [steps]
  | succ n ih =>
    have hi := ih (isL2Contraction_mul hw (step_contraction hq (u n)))
    have hd := abs_trace_step_diff_le hq (u n) hw (steps_contraction hq u n)
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub] at hd
    rw [steps, steps, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    exact (abs_sub_le _ _ _).trans ((add_le_add hi hd).trans_eq (by push_cast; ring))

private theorem expand_steps {m : ℕ} {W : Mat} {c : ℝ}
    (hw : ∀ u : ℕ → Fin 3, |(W * steps (stepP K) u m).trace| ≤ c) :
    |(W * transferM K ^ m).trace| ≤ 3 ^ m * c := by
  suffices h : ∀ l n : ℕ, l + n = m → ∀ u : ℕ → Fin 3,
      |(W * transferM K ^ l * steps (stepP K) u n).trace| ≤ 3 ^ l * c by
    simpa [steps] using h m 0 rfl (fun _ => 0)
  intro l
  induction l with
  | zero =>
    intro n hn u
    obtain rfl : m = n := by omega
    simpa using hw u
  | succ l ih =>
    intro n hn u
    have ht : transferM K = ∑ t : Fin 3, stepP K t := by
      rw [transferM, four_localProj_sub_one_eq_sum, Matrix.mul_sum]
      rfl
    rw [pow_succ, ← Matrix.mul_assoc]
    conv_lhs => arg 1; arg 1; lhs; rhs; rw [ht]
    rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum]
    apply (abs_sum_le_sum_abs _ _).trans
    have hb (t : Fin 3) :
        |(W * transferM K ^ l * stepP K t * steps (stepP K) u n).trace| ≤ 3 ^ l * c := by
      rw [Matrix.mul_assoc, ← extend_steps]
      exact ih (n + 1) (by omega) _
    refine (sum_le_sum fun t _ => hb t).trans_eq ?_
    simp [pow_succ]
    ring

local notation "V₀" => Row12CubicChartTracePush.incl K

private def rootWeight (d : T → ℝ) : Mat := V₀ * diagonal d * V₀ᵀ

private theorem root_contraction {d : T → ℝ} (hd : ∀ i, |d i| ≤ 1) :
    IsL2Contraction (rootWeight d) := by
  let w : Option K → ℝ
    | none => 0
    | some x => if h : x ∈ T then d ⟨x, h⟩ else 0
  have he : rootWeight d = diagonal w := by
    ext i j
    cases i with
    | none => simp [rootWeight, Matrix.mul_apply, incl, diagonal_apply, w]
    | some x =>
      by_cases hx : x ∈ T
      · have he (y : T) : some x = some y.val ↔ (⟨x, hx⟩ : T) = y := by
          simp [Subtype.ext_iff]
        simp only [rootWeight, Matrix.mul_apply, incl, of_apply, transpose_apply, he,
          ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte, diagonal_apply]
        simp [w, hx, eq_comm]
      · have he (y : T) : some x ≠ some y.val :=
          fun e => hx ((Option.some.inj e).symm ▸ y.property)
        simp [rootWeight, Matrix.mul_apply, incl, diagonal_apply, w, hx, he]
  rw [he]
  apply isL2Contraction_diagonal
  rintro (_ | x)
  · simp [w]
  · simp only [w]
    split_ifs
    · exact hd _
    · norm_num

private theorem root_trace (d : T → ℝ) (B : Mat) :
    (rootWeight d * B).trace = ∑ i, d i * B (some i.val) (some i.val) := by
  rw [rootWeight, Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm,
    Matrix.mul_assoc, Matrix.trace]
  simp only [Matrix.diag_apply, diagonal_mul]
  simp [incl, Matrix.mul_apply]

def rootCost (n : ℕ) : ℝ := 3 ^ (n + 2) * (closeCost n + 8 * (n + 2 : ℕ))

private theorem root_transfer (hq : Fintype.card K % 4 = 1)
    {d : T → ℝ} (hd : ∀ i, |d i| ≤ 1) (n : ℕ) :
    |(rootWeight d * transferM K ^ (n + 2)).trace| ≤ rootCost n * R := by
  rw [rootCost, mul_assoc]
  apply expand_steps
  intro u
  have hr : 1 ≤ R := by
    rw [Real.one_le_sqrt]
    exact_mod_cast Fintype.card_pos
  have ha : |(rootWeight d * steps (stepA K) u (n + 2)).trace| ≤ closeCost n * R := by
    rw [root_trace]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hu (i : T) := (abs_mul (d i) _).trans_le
      (mul_le_mul (hd i) (root_bound hq u n i) (abs_nonneg _) zero_le_one)
    refine (sum_le_sum fun i _ => hu i).trans ?_
    rw [sum_const, nsmul_eq_mul, card_univ, one_mul]
    have hn : N ≤ Q := by
      rw [Fintype.card_coe]
      exact_mod_cast Finset.card_le_univ T
    refine (mul_le_mul_of_nonneg_right hn (by unfold closeCost; positivity)).trans_eq ?_
    rw [← mul_div_assoc, div_eq_iff (by positivity), mul_assoc,
      Real.mul_self_sqrt (by positivity), mul_comm]
  have he := replace_steps hq u (n + 2) (root_contraction hd)
  rw [add_mul]
  have h := ((abs_sub_abs_le_abs_sub _ _).trans he).trans
    (le_mul_of_one_le_right (by positivity) hr)
  linarith only [h, ha]

def pathCost (p : ℝ[X]) (n : ℕ) := (1 + sizePoly p) * (7 * rootCost n)

/-- Any bounded polynomial weight can be left at the closing vertex. -/
private theorem weighted_path (hq : Fintype.card K % 4 = 1) (hn : 13 ≤ Fintype.card K)
    (p : ℝ[X]) (n : ℕ) :
    |normTrace (D K p * path K (n + 1))| ≤ pathCost p n / R := by
  let a := 1 + sizePoly p
  have ha : 0 < a := by unfold a sizePoly; positivity
  let d : T → ℝ := fun i => p.eval (vertexV K i) / a
  have hd (i : T) : |d i| ≤ 1 := by
    rw [show d i = _ / a from rfl, abs_div, abs_of_pos ha, div_le_iff₀ ha, one_mul]
    exact (eval_bound hq p i).trans (le_add_of_nonneg_left zero_le_one)
  have he : (rootWeight d * transferM K ^ (n + 2)).trace =
      3 * (diagonal d * path K (n + 1)).trace := by
    rw [rootWeight, Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm,
      Matrix.mul_assoc, Matrix.mul_assoc, pow_succ _ (n + 1), Matrix.mul_assoc,
      transfer_v, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.trace_smul, smul_eq_mul, path]
  have ht := root_transfer hq hd n
  rw [he, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at ht
  have hc : 0 ≤ rootCost n := by unfold rootCost closeCost; positivity
  have hb := norm_bound hq hn (x := (diagonal d * path K (n + 1)).trace)
    (y := 0) hc (by
      rw [zero_mul, sub_zero]
      linarith [abs_nonneg (diagonal d * path K (n + 1)).trace])
  have hp : D K p = a • diagonal d := by
    rw [D, ← diagonal_smul]
    congr 1
    ext i
    simp [d, mul_div_cancel₀ _ ha.ne']
  rw [sub_zero] at hb
  rw [hp, Matrix.smul_mul, normTrace, Matrix.trace_smul, smul_eq_mul, mul_div_assoc,
    abs_mul, abs_of_pos ha, pathCost, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hb ha.le

local notation "B₀" => squarePart K

private theorem root_five_identity (hq : Fintype.card K % 4 = 1) :
    L * B₀ * B₀ = (1 / 256 : ℝ) • path K 4 + (5 / 256 : ℝ) • path K 2 +
      (9 / 128 : ℝ) • L := by
  rw [path_step hq 2, path_step hq 1, path_step hq 0, path_one hq, path_zero]
  simp only [squarePart, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  module

private theorem root_six_identity (hq : Fintype.card K % 4 = 1) :
    B₀ * B₀ * B₀ = (1 / 1024 : ℝ) • path K 5 + (1 / 256 : ℝ) • path K 3 +
      (25 / 1024 : ℝ) • path K 1 + (3 / 512 : ℝ) • 1 := by
  rw [path_step hq 3, path_step hq 2, path_step hq 1, path_step hq 0, path_one hq, path_zero]
  simp only [squarePart, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  module

private theorem root_three_identity (hq : Fintype.card K % 4 = 1) :
    L * B₀ = (1 / 16 : ℝ) • path K 2 + (3 / 16 : ℝ) • L := by
  rw [path_step hq 0, path_one hq, path_zero]
  simp only [squarePart, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  module

private theorem root_four_identity (hq : Fintype.card K % 4 = 1) :
    B₀ * B₀ = (1 / 64 : ℝ) • path K 3 + (1 / 32 : ℝ) • path K 1 +
      (3 / 64 : ℝ) • 1 := by
  rw [path_step hq 1, path_step hq 0, path_one hq, path_zero]
  simp only [squarePart, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  module

def oddCost (p : ℝ[X]) := (pathCost p 3 + 5 * pathCost p 1) / 256

def evenCost (p : ℝ[X]) :=
  (pathCost p 4 + 4 * pathCost p 2 + 25 * pathCost p 0) / 1024 +
    3 / 512 * err p

theorem abs_root_five (hq : Fintype.card K % 4 = 1) (hn : 13 ≤ Fintype.card K)
    (p : ℝ[X]) :
    |normTrace (D K p * (L * B₀ * B₀))| ≤ oddCost p / R := by
  have he := trace_DXD hq p 1
  rw [D_one, Matrix.mul_one] at he
  rw [root_five_identity hq]
  simp only [Matrix.mul_add, Matrix.mul_smul, normTrace_add', normTrace_smul', he, mul_zero,
    add_zero]
  rw [oddCost, div_right_comm, add_div, mul_div_assoc 5 _ R, abs_le]
  constructor <;> linarith only [abs_le.mp (weighted_path hq hn p 3),
    abs_le.mp (weighted_path hq hn p 1)]

theorem abs_root_six (hq : Fintype.card K % 4 = 1) (hn : 13 ≤ Fintype.card K)
    (p : ℝ[X]) :
    |normTrace (D K p * (B₀ * B₀ * B₀)) - mean p * (3 / 512)| ≤ evenCost p / R := by
  rw [root_six_identity hq]
  simp only [Matrix.mul_add, Matrix.mul_smul, normTrace_add', normTrace_smul', Matrix.mul_one]
  unfold evenCost
  rw [add_div, div_right_comm, add_div _ _ R, add_div _ _ R, mul_div_assoc 4 _ R,
    mul_div_assoc 25 _ R,
    mul_div_assoc (3 / 512), abs_le]
  constructor <;> linarith only [abs_le.mp (weighted_path hq hn p 4),
    abs_le.mp (weighted_path hq hn p 2), abs_le.mp (weighted_path hq hn p 0),
    abs_le.mp (abs_trace_D hq hn p)]

private theorem abs_root_three (hq : Fintype.card K % 4 = 1) (hn : 13 ≤ Fintype.card K)
    (p : ℝ[X]) :
    |normTrace (D K p * (L * B₀))| ≤ (pathCost p 1 / 16) / R := by
  have he := trace_DXD hq p 1
  rw [D_one, Matrix.mul_one] at he
  rw [root_three_identity hq, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
    normTrace_add', normTrace_smul', normTrace_smul', he, div_right_comm, abs_le]
  constructor <;> linarith only [abs_le.mp (weighted_path hq hn p 1)]

private theorem abs_root_four (hq : Fintype.card K % 4 = 1) (hn : 13 ≤ Fintype.card K)
    (p : ℝ[X]) (hp : mean p = 0) :
    |normTrace (D K p * (B₀ * B₀))| ≤
      (pathCost p 2 / 64 + pathCost p 0 / 32 + 3 / 64 * err p) / R := by
  rw [root_four_identity hq]
  simp only [Matrix.mul_add, Matrix.mul_smul, normTrace_add', normTrace_smul', Matrix.mul_one]
  rw [add_div, add_div, div_right_comm, div_right_comm (pathCost p 0),
    mul_div_assoc (3 / 64), abs_le]
  constructor <;> linarith only [abs_le.mp (weighted_path hq hn p 2),
    abs_le.mp (weighted_path hq hn p 0), abs_le.mp (abs_trace_D hq hn p), hp]

private theorem switch (A B : ChartMat K) : normTrace (A * B) = normTrace (B * A) := by
  rw [normTrace, trace_mul_comm]
  rfl

private theorem cross (p : ℝ[X]) (A : ChartMat K) :
    normTrace (sandwich K p * A) = normTrace (D K p * (L * A * L)) := by
  rw [sandwich, Matrix.mul_assoc, Matrix.mul_assoc, switch L]
  simp only [Matrix.mul_assoc]

private theorem commute_square : Commute L B₀ :=
  (Commute.refl L |>.mul_right (.refl _)).sub_right ((Commute.one_right _).smul_right _)

def oddInnerCost (p : ℝ[X]) := oddCost p + pathCost p 1 / 16 / 4

def evenInnerCost (p : ℝ[X]) :=
  evenCost p + (pathCost p 2 / 64 + pathCost p 0 / 32 + 3 / 64 * err p) / 4

theorem abs_inner_five (hq : Fintype.card K % 4 = 1) (hn : 13 ≤ Fintype.card K)
    (p : ℝ[X]) :
    |normTrace (sandwich K p * (L * B₀))| ≤ oddInnerCost p / R := by
  have he : L * (L * B₀) * L = L * B₀ * B₀ + (1 / 4 : ℝ) • (L * B₀) := by
    simp only [squarePart, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_one, Matrix.mul_assoc]
    module
  rw [cross, he, Matrix.mul_add, Matrix.mul_smul, normTrace_add', normTrace_smul',
    oddInnerCost, add_div, div_right_comm _ 4, abs_le]
  constructor <;> linarith only [abs_le.mp (abs_root_five hq hn p),
    abs_le.mp (abs_root_three hq hn p)]

theorem abs_inner_six (hq : Fintype.card K % 4 = 1) (hn : 13 ≤ Fintype.card K)
    (p : ℝ[X]) (hp : mean p = 0) :
    |normTrace (sandwich K p * (B₀ * B₀))| ≤ evenInnerCost p / R := by
  have he : L * (B₀ * B₀) * L = B₀ * B₀ * B₀ + (1 / 4 : ℝ) • (B₀ * B₀) := by
    simp only [squarePart, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
    module
  rw [cross, he, Matrix.mul_add, Matrix.mul_smul, normTrace_add', normTrace_smul',
    evenInnerCost, add_div, div_right_comm _ 4, abs_le]
  have hs := abs_root_six hq hn p
  rw [hp, zero_mul, sub_zero] at hs
  constructor <;> linarith only [abs_le.mp hs, abs_le.mp (abs_root_four hq hn p hp)]

/-- In a cycle with five or six ordinary edges, at most one vertex has
a nonconstant weight. It can also be inside a double edge. -/
inductive Rooted : ℝ[X] → ℝ[X] → ℝ[X] → Side ℝ[X] → Side ℝ[X] → Side ℝ[X] → Prop
  | first (p) : Rooted p 1 1 .edge (.two 1) (.two 1)
  | second (p) : Rooted p 1 1 (.two 1) .edge (.two 1)
  | third (p) : Rooted p 1 1 (.two 1) (.two 1) .edge
  | sixth (p) : Rooted p 1 1 (.two 1) (.two 1) (.two 1)
  | left (p) (hp : mean p = 0) : Rooted 1 1 1 (.two p) .edge (.two 1)
  | right (p) (hp : mean p = 0) : Rooted 1 1 1 (.two p) (.two 1) .edge
  | inside (p) (hp : mean p = 0) : Rooted 1 1 1 (.two p) (.two 1) (.two 1)
  | rotate {p r s a c d} : Rooted p r s a c d → Rooted r s p c d a

private theorem rotate_prediction (p r s : ℝ[X]) (a c d : Side ℝ[X]) :
    prediction3 mean p r s a c d = prediction3 mean r s p c d a := by
  unfold prediction3 Row12CubicChartTracePush.inner
  rw [show middle a * middle c * middle d = middle c * middle d * middle a by ring]
  ring

private theorem single_leg (p : ℝ[X]) :
    leg K p (.two 1) = D K p * B₀ := by
  simp only [leg, polyCore, sandwich, D_one, mean_one, Matrix.mul_one, squarePart]

private theorem one_weight {p r s : ℝ[X]} {a c d : Side ℝ[X]} (h : Rooted p r s a c d) :
    ∃ C : ℝ, ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K],
      Fintype.card K % 4 = 1 → 13 ≤ Fintype.card K →
      |circuit (leg K p a) (leg K r c) (leg K s d) - prediction3 mean p r s a c d| ≤
        C / Real.sqrt (Fintype.card K) := by
  induction h with
  | rotate h ih =>
    obtain ⟨C, hc⟩ := ih
    refine ⟨C, fun K _ _ _ hq hn => ?_⟩
    have ht := hc K hq hn
    rw [circuit_rotate, rotate_prediction] at ht
    exact ht
  | first p =>
    refine ⟨oddCost p, fun K _ _ _ hq hn => ?_⟩
    simp only [single_leg]
    simp only [D_one, Matrix.one_mul, leg, polyCore, circuit, prediction3, factor,
      zero_mul, mul_zero, sub_zero, Matrix.mul_assoc]
    simpa only [Matrix.mul_assoc] using abs_root_five hq hn p
  | second p =>
    refine ⟨oddCost p, fun K _ _ _ hq hn => ?_⟩
    simp only [single_leg]
    simp only [D_one, leg, polyCore, circuit, prediction3, factor,
      one_mul, zero_mul, mul_zero, sub_zero]
    rw [Matrix.mul_assoc (D K p), commute_square.eq.symm, Matrix.mul_assoc (D K p)]
    exact abs_root_five hq hn p
  | third p =>
    refine ⟨oddCost p, fun K _ _ _ hq hn => ?_⟩
    simp only [single_leg]
    simp only [D_one, Matrix.one_mul, leg, polyCore, circuit, prediction3, factor,
      zero_mul, mul_zero, sub_zero]
    rw [Matrix.mul_assoc (D K p), Matrix.mul_assoc (D K p),
      (commute_square.mul_right commute_square).eq.symm,
      ← Matrix.mul_assoc (localX K)]
    exact abs_root_five hq hn p
  | sixth p =>
    refine ⟨evenCost p, fun K _ _ _ hq hn => ?_⟩
    have he : prediction3 mean p 1 1 (.two 1) (.two 1) (.two 1) = mean p * (3 / 512) := by
      norm_num [prediction3, factor, middle, Row12CubicChartTracePush.inner, mean_one]
    rw [he]
    simp only [single_leg, D_one, Matrix.one_mul, circuit, Matrix.mul_assoc]
    simpa only [Matrix.mul_assoc] using abs_root_six hq hn p
  | left p hp =>
    refine ⟨oddInnerCost p, fun K _ _ _ hq hn => ?_⟩
    simp only [single_leg]
    simp only [leg, polyCore, hp, zero_div, zero_smul, sub_zero, D_one,
      circuit, prediction3, factor, one_mul, zero_mul, mul_zero]
    rw [Matrix.mul_assoc]
    exact abs_inner_five hq hn p
  | right p hp =>
    refine ⟨oddInnerCost p, fun K _ _ _ hq hn => ?_⟩
    simp only [single_leg]
    simp only [leg, polyCore, hp, zero_div, zero_smul, sub_zero, D_one,
      Matrix.one_mul, circuit, prediction3, factor, zero_mul, mul_zero]
    rw [Matrix.mul_assoc, commute_square.eq.symm]
    exact abs_inner_five hq hn p
  | inside p hp =>
    refine ⟨evenInnerCost p, fun K _ _ _ hq hn => ?_⟩
    simp only [single_leg]
    simp only [leg, polyCore, hp, zero_div, zero_smul, sub_zero, D_one,
      circuit, prediction3, middle, Row12CubicChartTracePush.inner, mean_one,
      mul_one, one_mul, mul_zero, add_zero]
    rw [Matrix.mul_assoc]
    exact abs_inner_six hq hn p hp

theorem abs_distinct_of_rooted {p r s : ℝ[X]} {a c d : Side ℝ[X]} (h : Rooted p r s a c d) :
    ∃ C : ℝ, ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K],
      Fintype.card K % 4 = 1 → 13 ≤ Fintype.card K →
      |distinct (leg K p a) (leg K r c) (leg K s d) - prediction3 mean p r s a c d| ≤
        C / Real.sqrt (Fintype.card K) := by
  obtain ⟨C, hc⟩ := one_weight h
  refine ⟨cost p r s a c d + C, fun K _ _ _ hq hn => ?_⟩
  have hd := abs_repeated_vertices hq hn p r s a c d
  rw [abs_sub_comm] at hd
  rw [add_div]
  exact (abs_sub_le _ _ _).trans (add_le_add hd (hc K hq hn))

end Root

section Reduction

open Polynomial hiding degree monomial factor

variable (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]

private theorem off_leg (p : ℝ[X]) (a : Side ℝ[X]) :
    off (leg K p a) = D K p * off (polyCore K a) := by
  ext i j
  simp only [off_apply, leg, D, diagonal_mul, mul_ite, mul_zero]

private theorem core_symm (hq : Fintype.card K % 4 = 1) (a : Side ℝ[X]) :
    (off (polyCore K a)).IsSymm := by
  have hs : (polyCore K a).IsSymm := by
    cases a with
    | edge => exact localX_isSymm hq
    | mark b => exact opBb_isSymm hq b
    | two t =>
      simp only [polyCore, sandwich, Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_mul,
        (localX_isSymm hq).eq, Matrix.transpose_smul, Matrix.transpose_one, D,
        Matrix.diagonal_transpose, Matrix.mul_assoc]
  rw [Matrix.IsSymm, off, Matrix.transpose_sub, hs.eq, Matrix.diagonal_transpose]

/-- Reversal interchanges the two endpoints of the first side, including when
the other two sides are signed. The diagonal cut is preserved exactly. -/
theorem distinct_reverse (hq : Fintype.card K % 4 = 1) (p r s : ℝ[X])
    (a c d : Side ℝ[X]) :
    distinct (leg K p a) (leg K r c) (leg K s d) =
      distinct (leg K r a) (leg K p d) (leg K s c) := by
  simp only [distinct, circuit, off_leg, normTrace]
  rw [← Matrix.trace_transpose]
  simp only [Matrix.transpose_mul, (core_symm hq _).eq, D, Matrix.diagonal_transpose,
    Matrix.mul_assoc]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, trace_mul_comm]
  simp only [Matrix.mul_assoc]

private theorem reverse_prediction (p r s : ℝ[X]) (a c d : Side ℝ[X]) :
    prediction3 mean p r s a c d = prediction3 mean r p s a d c := by
  simp only [prediction3, Row12CubicChartTracePush.inner, mul_comm, mul_left_comm, mul_assoc]
  ring

/-- Without a bare edge, sort the outer degrees by rotation and reversal.
With a bare edge, put the smaller degree first on that edge.
All ordinary words with at most one nonconstant factor drop out. -/
def SmallerResidual : Prop :=
  ∀ (i j k : ℕ) (a c d : Side ℝ[X]), BasicSide a → BasicSide c → BasicSide d →
    singles c = 0 → singles d = 0 → k ≤ 2 →
    i ≤ 2 → i ≤ j → (singles a = 0 → j ≤ k) →
    ¬Rooted (chebUPoly i) (chebUPoly j) (chebUPoly k) a c d →
    Tendsto (fun n => distinct (leg (F n) (chebUPoly i) a) (leg (F n) (chebUPoly j) c)
      (leg (F n) (chebUPoly k) d)) atTop
        (𝓝 (prediction3 mean (chebUPoly i) (chebUPoly j) (chebUPoly k) a c d))

private def Converges (i j k : ℕ) (a c d : Side ℝ[X]) :=
  Tendsto (fun n => distinct (leg (F n) (chebUPoly i) a) (leg (F n) (chebUPoly j) c)
    (leg (F n) (chebUPoly k) d)) atTop
      (𝓝 (prediction3 mean (chebUPoly i) (chebUPoly j) (chebUPoly k) a c d))

private theorem cycle {i j k : ℕ} {a c d : Side ℝ[X]} (h : Converges F i j k a c d) :
    Converges F j k i c d a := by
  unfold Converges at *
  rw [rotate_prediction] at h
  exact h.congr fun _ => circuit_rotate _ _ _

private theorem reflect_limit (hq : ∀ n, Fintype.card (F n) % 4 = 1)
    {i j k : ℕ} {a c d : Side ℝ[X]} (h : Converges F i j k a c d) :
    Converges F j i k a d c := by
  unfold Converges at *
  rw [reverse_prediction] at h
  exact h.congr fun n => distinct_reverse (hq n) _ _ _ _ _ _

theorem residual_of_smaller (hq : ∀ n, Fintype.card (F n) % 4 = 1)
    (hg : Tendsto (fun n => Fintype.card (F n)) atTop atTop) (h : SmallerResidual F) :
    Residual F := by
  have solve (i j k : ℕ) (a c d : Side ℝ[X]) (ha : BasicSide a) (hc : BasicSide c)
      (hd : BasicSide d) (h₁ : singles c = 0) (h₂ : singles d = 0) (hk : k ≤ 2)
      (hi : i ≤ 2) (hij : i ≤ j) (hmin : singles a = 0 → j ≤ k) : Converges F i j k a c d := by
    by_cases hr : Rooted (chebUPoly i) (chebUPoly j) (chebUPoly k) a c d
    · obtain ⟨C, hb⟩ := abs_distinct_of_rooted hr
      unfold Converges
      rw [← tendsto_sub_nhds_zero_iff]
      exact small_error F hq hg C fun n => hb (F n)
    exact h i j k a c d ha hc hd h₁ h₂ hk hi hij hmin hr
  intro i j k a c d ha hc hd h₁ h₂ hk hij _
  by_cases he : singles a = 0
  · rcases le_total i j with hij' | hji
    · rcases le_total j k with hjk | hkj
      · exact solve i j k a c d ha hc hd h₁ h₂ hk (by omega) (by omega) (by omega)
      rcases le_total i k with hik | hki
      · exact cycle F (reflect_limit F hq (solve i k j d c a hd hc ha h₁ he
          (by omega) (by omega) (by omega) (by omega)))
      exact cycle F (solve k i j d a c hd ha hc he h₁
        (by omega) (by omega) (by omega) (by omega))
    · rcases le_total i k with hik | hki
      · exact reflect_limit F hq (solve j i k a d c ha hd hc h₂ h₁ hk
          (by omega) (by omega) (by omega))
      rcases le_total j k with hjk | hkj
      · exact cycle F (cycle F (solve j k i c d a hc hd ha h₂ he
          (by omega) (by omega) (by omega) (by omega)))
      exact cycle F (cycle F (reflect_limit F hq (solve k j i c a d hc ha hd he h₂
        (by omega) (by omega) (by omega) (by omega))))
  rcases le_total i j with hle | hle
  · exact solve i j k a c d ha hc hd h₁ h₂ hk (by omega) hle (by omega)
  exact reflect_limit F hq (solve j i k a d c ha hd hc h₂ h₁ hk (by omega) hle (by omega))

theorem tendsto_chart_cube_of_smaller_residual (p : ℕ → ℕ) [∀ n, Fact (p n).Prime]
    (hp : ∀ n, p n % 4 = 1) (hg : Tendsto p atTop atTop)
    (h : SmallerResidual (fun n => ZMod (p n))) (b : ℝ) :
    Tendsto (fun n => normTrace (compressed b (p n) ^ 3)) atTop (𝓝 (chartCube b)) :=
  tendsto_chart_cube_of_residual p hp hg
    (residual_of_smaller _ (by simpa using hp) (by simpa using hg) h) b

end Reduction

end Paley.FreeProb.Rows9And11And12HigherMomentTailPush

end
