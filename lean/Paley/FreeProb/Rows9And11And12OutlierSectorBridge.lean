/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.FreeProb.Rows9And11FiniteFieldSpectralMomentBridge
public import Paley.FreeProb.Row12QuantitativeDegreeTransferBridge
import all Paley.FreeProb.SignChartAndCliqueFaces
import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.FreeProb.Rows9And11And12OutlierSectorBridge

open Paley.Tree Paley.Tree.Realization Paley.Quartet Paley.Spectral
open Filter Topology MeasureTheory Matrix WeightedInverse FiveFaceCliqueBridge
open Rows9And11DominanceDiagnosticAndFiniteFieldPush Row9BocaFreeProductRepair
open Rows9And11FiniteFieldSpectralMomentBridge Rows9And11TreeMomentComparisonBridge
open Row12SpectralTailAndAnchorBridge Row12QuantitativeDegreeTransferBridge
open Row12TwoCopyOperatorBridge CliqueFrameArithmeticBridge TwoCopiesRowLimitBridge
open Row12IndependentMarkBridge Row12DistinctTripleRepair
open scoped Matrix BigOperators

private theorem traceRoot_le {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (ha : A.PosSemidef) {r : ℝ} (hr : 0 ≤ r) (h : ∀ v, v ⬝ᵥ A *ᵥ v ≤ r * (v ⬝ᵥ v))
    {k : ℕ} (hk : k ≠ 0) : normTrace (A ^ k) ^ (k : ℝ)⁻¹ ≤ r := by
  let H := ha.isHermitian
  have he (i : ι) : H.eigenvalues i ≤ r := by
    have hn := orthonormal_iff_ite.mp H.eigenvectorBasis.orthonormal i i
    simp only [PiLp.inner_apply, RCLike.inner_apply] at hn
    have hb := h ⇑(H.eigenvectorBasis i)
    rw [H.mulVec_eigenvectorBasis, dotProduct_smul, smul_eq_mul] at hb
    have hv : ⇑(H.eigenvectorBasis i) ⬝ᵥ ⇑(H.eigenvectorBasis i) = 1 := by
      simpa [dotProduct] using hn
    simpa only [hv, mul_one] using hb
  have ht : (A ^ k).trace = ∑ i, H.eigenvalues i ^ k := by
    conv_lhs => rw [← specFun_id H, ← specFun_pow, trace_specFun]
    rfl
  have hp : 0 ≤ normTrace (A ^ k) :=
    div_nonneg (ha.pow k).trace_nonneg (Nat.cast_nonneg _)
  apply (pow_le_pow_iff_left₀ (Real.rpow_nonneg hp _) hr hk).mp
  rw [Real.rpow_inv_natCast_pow hp hk, normTrace, ht]
  cases isEmpty_or_nonempty ι with
  | inl hi => simpa using pow_nonneg hr k
  | inr hi =>
    apply (div_le_iff₀ (by positivity)).mpr
    simpa [mul_comm] using Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => pow_le_pow_left₀ (ha.eigenvalues_nonneg i) (he i) k)

theorem growingShiftedMoments_iff_finiteFieldSpectralBound (p : Test) (b : ℝ) :
    GrowingShiftedMoments p b ↔ FiniteFieldSpectralBound p b := by
  refine ⟨finiteFieldSandwichBound_of_growing_shifted_moments, ?_⟩
  rintro ⟨e, he, hb⟩
  let k := fun q => max 1 (squareOrder q)
  have hk (q) : k q ≠ 0 := by unfold k; omega
  refine growingShiftedMoments_of_root_bound (le_refl (sandwichRadius p b)) hk ?_ ?_
  · apply tendsto_dimension_root.congr'
    filter_upwards [eventually_gt_atTop 1] with q hq
    have hl : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast hq)
    have ho : 0 < squareOrder q := by unfold squareOrder; positivity
    simp only [k, max_eq_right (show 1 ≤ squareOrder q from ho), one_div]
  intro δ hd
  filter_upwards [he.eventually (ge_mem_nhds hd)] with q hq
  intro inst h4
  have ha := shiftedOp_posSemidef (K := ZMod q) (by simpa using h4)
    (le_refl (sandwichRadius p b))
  refine traceRoot_le ha (add_nonneg (sandwichRadius_pos p b).le hd.le) (fun v => ?_) (hk q)
  rw [shiftedOp, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul, add_mul]
  exact add_le_add le_rfl ((hb q h4 v).trans
    (mul_le_mul_of_nonneg_right hq (Quartet.dotProduct_self_nonneg v)))

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

private theorem diag_commute (hq : Fintype.card K % 4 = 1) (π : Equiv.Perm (Fin 3))
    (f : ℝ → ℝ) : Commute (permMat K π) (diagF K f) := by
  change _ * _ = _ * _
  ext x y
  have h := congrFun (congrFun (commute_permMat_opV hq π) x) y
  simp only [opV, mul_diagonal, diagonal_mul] at h
  simp only [diagF, mul_diagonal, diagonal_mul]
  by_cases hz : permMat K π x y = 0
  · simp [hz]
  rw [mul_comm _ (permMat K π x y)] at h
  rw [mul_left_cancel₀ hz h, mul_comm]

theorem commute_finiteSandwichOp (hq : Fintype.card K % 4 = 1) (π : Equiv.Perm (Fin 3))
    (p : Test) (b : ℝ) : Commute (permMat K π) (finiteSandwichOp K p b) := by
  have hx : Commute (permMat K π) (localX K) := commute_permMat_localX hq π
  have hB : Commute (permMat K π) (opBb K b) := commute_permMat_opBb hq π b
  have hf := diag_commute hq π p.face.f
  have hl := diag_commute hq π p.face.ℓ
  have hc := (hx.pow_right 2).sub_right ((Commute.one_right _).smul_right (1 / 4 : ℝ))
  exact ((((diag_commute hq π p.face.a).add_right ((hl.mul_right hx).mul_right hf)).add_right
    ((hf.mul_right hx).mul_right hl)).add_right
    (((hf.mul_right hc).mul_right hf).smul_right p.g)).add_right ((hf.mul_right hB).mul_right hf)

/-- Reynolds projection for the six changes of base triple. -/
def trivialSector (K : Type) [Field K] [Fintype K] [DecidableEq K] : ChartMat K :=
  (6 : ℝ)⁻¹ • ∑ π : Equiv.Perm (Fin 3), permMat K π

theorem trivialSector_fixed (hq : Fintype.card K % 4 = 1) (π : Equiv.Perm (Fin 3)) :
    permMat K π * trivialSector K = trivialSector K := by
  rw [trivialSector, Matrix.mul_smul, Matrix.mul_sum]
  simp only [← permMat_mul hq]
  exact congrArg (fun A : ChartMat K => (6 : ℝ)⁻¹ • A)
    (Equiv.sum_comp (Equiv.mulLeft π) (permMat K))

theorem trivialSector_isSymm (K : Type) [Field K] [Fintype K] [DecidableEq K] :
    (trivialSector K).IsSymm := by
  rw [Matrix.IsSymm, trivialSector, Matrix.transpose_smul, Matrix.transpose_sum]
  simp only [permMat_transpose]
  exact congrArg (fun A : ChartMat K => (6 : ℝ)⁻¹ • A)
    (Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin 3))) (permMat K))

theorem trivialSector_projection (hq : Fintype.card K % 4 = 1) :
    trivialSector K * trivialSector K = trivialSector K := by
  conv_lhs => lhs; unfold trivialSector
  rw [Matrix.smul_mul, Matrix.sum_mul]
  simp [trivialSector_fixed hq, Fintype.card_perm, Nat.factorial, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul]

theorem finiteSandwichOp_split (hq : Fintype.card K % 4 = 1) (p : Test) (b : ℝ) :
    let P := trivialSector K
    let A := finiteSandwichOp K p b
    A = P * A * P + (1 - P) * A * (1 - P) := by
  intro P A
  have hc : P * A = A * P := by
    unfold P trivialSector
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.sum_mul, Matrix.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun π _ => (commute_finiteSandwichOp hq π p b).eq)
  have hp : P * P = P := trivialSector_projection hq
  rw [sub_mul, one_mul, mul_sub, mul_one, sub_mul, hc, Matrix.mul_assoc, hp]
  abel

/-- The sign convention is a lower bound for the chart operator. -/
abbrev Family := ∀ (q : ℕ) [Fact q.Prime], ChartMat (ZMod q)

/-- The frame cost of a sum of rank-one corrections is the average weighted
squared overlap. The vectors need not be orthogonal. -/
theorem frame_overlap (S : Finset (Option K)) {r : ℕ} (w : Fin r → ℝ)
    (u : Fin r → localSet K → ℝ) :
    normTrace (cliqueFrame S * ∑ j, w j • vecMulVec (u j) (u j)) =
      𝔼 T ∈ orderedTriples S, ∑ j, w j * (u j ⬝ᵥ cliqueChartVec S T) ^ 2 := by
  rw [normTrace_cliqueFrame_mul]
  apply Finset.expect_congr rfl
  intro T _
  rw [Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hv : vecMulVec (u j) (u j) *ᵥ cliqueChartVec S T =
      (u j ⬝ᵥ cliqueChartVec S T) • u j := by
    ext i
    simp [mulVec, vecMulVec, dotProduct, Finset.mul_sum, mul_comm, mul_assoc]
  rw [smul_mulVec, hv, dotProduct_smul, dotProduct_smul, dotProduct_comm (cliqueChartVec S T)]
  simp [sq]

/-- A correction may be large on exceptional directions. Only its mean quadratic
form on normalized clique charts must be small. -/
def FrameCorrection (A : Family) (c : ℝ) : Prop :=
  ∀ seq : PrimeCliqueSeq, Tendsto seq.p atTop atTop →
    Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop (𝓝 c) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      have : Fact (seq.p k).Prime := seq.prime k
      ∃ E : ChartMat (ZMod (seq.p k)), (A (seq.p k) + ε • 1 + E).PosSemidef ∧
        normTrace (cliqueFrame (seq.S k) * E) ≤ ε

/-- The logarithm pays for the unconditional second moment of the clique frame. -/
def BulkTail (A : Family) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → ∀ᶠ q in atTop, ∀ [Fact q.Prime], q % 4 = 1 →
    ∃ h : (A q).IsHermitian, Real.log (q : ℝ) * normTrace (tailPart h ε * tailPart h ε) ≤ δ

theorem frameCorrection_of_bulkTail {A : Family} {c : ℝ} (hc : 0 < c) (h : BulkTail A) :
    FrameCorrection A c := by
  intro seq hp hr ε hε
  have : ∀ k, Fact (seq.p k).Prime := seq.prime
  obtain ⟨C, hC, hf⟩ := CliqueFrameSecondMoment.tau_cliqueFrame_sq_le_unconditional
    (c / 2) (half_pos hc)
  filter_upwards [hp.eventually (h ε hε (ε ^ 2 / C) (by positivity)),
    hr.eventually (lt_mem_nhds (half_lt_self hc)),
    seq.card_tendsto.eventually (eventually_ge_atTop 6)] with k hk hratio hn
  obtain ⟨ha, ht⟩ := hk (seq.mod_four k)
  have hs : 0 < Real.sqrt (seq.p k : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast (seq.prime k).out.pos)
  have hF := hf _ (seq.mod_four k) _ (seq.clique k) hn ((lt_div_iff₀ hs).mp hratio).le
  rw [sq] at hF
  refine ⟨tailPart ha ε, add_smul_one_add_tailPart_posSemidef ha hε.le, ?_⟩
  have he := tailPart_isSymm ha ε
  apply le_trans (le_abs_self _)
  apply le_trans (Real.abs_le_sqrt (normTrace_mul_sq_le (cliqueFrame_isSymm _) he))
  rw [Real.sqrt_le_left hε.le]
  apply (mul_le_mul_of_nonneg_right hF (normTrace_mul_self_nonneg he)).trans
  rw [mul_assoc, mul_comm C]
  exact (le_div_iff₀ hC).mp ht

private theorem frame_lower {A : Family} {c : ℝ} (h : FrameCorrection A c)
    (seq : PrimeCliqueSeq) (hp : Tendsto seq.p atTop atTop)
    (hr : Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop (𝓝 c))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop,
      have : Fact (seq.p k).Prime := seq.prime k
      (-ε) ≤ normTrace (cliqueFrame (seq.S k) * A (seq.p k)) := by
  have : ∀ k, Fact (seq.p k).Prime := seq.prime
  filter_upwards [h seq hp hr _ (half_pos hε)] with k hk
  obtain ⟨E, hpos, he⟩ := hk
  have hq := Row5SineDiagonalization.card_zmod_mod_four (seq.p k) (seq.mod_four k)
  have hz : 0 ≤ normTrace (cliqueFrame (seq.S k) * (A (seq.p k) + (ε / 2) • 1 + E)) := by
    rw [normTrace_cliqueFrame_mul]
    exact Finset.expect_nonneg fun T _ => by
      simpa only [star_trivial] using hpos.dotProduct_mulVec_nonneg (cliqueChartVec (seq.S k) T)
  rw [Matrix.mul_add, Matrix.mul_add, normTrace_add, normTrace_add, Matrix.mul_smul,
    Matrix.mul_one] at hz
  have ht := normTrace_cliqueFrame hq (seq.clique k) (seq.card_ge_five k)
  simp only [normTrace, trace_smul, smul_eq_mul, mul_div_assoc] at hz he ht ⊢
  rw [ht] at hz
  linarith

def negativeSandwich (p : Test) (b : ℝ) : Family :=
  fun q => -finiteSandwichOp (ZMod q) p b

def compressed (b : ℝ) : Family := fun _ => chartCompressed chartShift b

private theorem dominance {σ : Measure ℝ} [IsProbabilityMeasure σ]
    {B : H σ →L[ℝ] H σ} {p : Test} {b c : ℝ}
    (h : FrameCorrection (negativeSandwich p b) c) : LimitDominance p B c := by
  intro seq ν hs hr hv
  refine ⟨0, fun _ _ => le_rfl, ?_⟩
  have ht := tendsto_finiteFaceSandwich seq hs hr hv p b
  apply le_of_forall_pos_le_add
  intro ε hε
  simp only [LinearMap.zero_apply, zero_add]
  apply le_of_tendsto ht
  filter_upwards [frame_lower h seq hs.tendsto_atTop hr hε] with k hk
  have : Fact (seq.p k).Prime := seq.prime k
  simp only [negativeSandwich, Matrix.mul_neg, normTrace, trace_neg, neg_div, neg_le_neg_iff]
    at hk
  rw [finiteFaceSandwich, ← normTrace_cliqueFrame_mul]
  exact hk

theorem row9_of_frameCorrection
    (h : FrameCorrection (negativeSandwich WeightedInverse.weighted WeightedTree.b')
      (65785 / 100000)) :
    paleyCliqueConst < ((65785 / 100000 : ℝ) : EReal) :=
  cliqueBound_c65785_of_dominance (dominance (σ := cubicLaw) h)

theorem row11_of_frameCorrection
    (h : FrameCorrection (negativeSandwich semiweight Degree8.b') (63299 / 100000)) :
    paleyCliqueConst < ((63299 / 100000 : ℝ) : EReal) :=
  cliqueBound_c63299_of_dominance (dominance (σ := semicircle) h)

theorem row12_of_frameCorrection {b : ℝ} (h : FrameCorrection (compressed b) (5 / 8)) :
    paleyCliqueConst < ((5 / 8 : ℝ) : EReal) := by
  by_contra! hle
  obtain ⟨seq, -, hp, hr⟩ :=
    Higher.SignedChainBridge.exists_primeCliqueSeq_of_le_paleyCliqueConst (by norm_num) hle
  have : ∀ k, Fact (seq.p k).Prime := seq.prime
  have hint := eventually_finiteInteriorEnergy_le seq hp hr
  have hext := eventually_cleanFiniteExteriorEnergy_le seq hp hr
  refine fiveEighths_no_primeCliqueSeq_of_cleanEnergy seq hp hr
    (tendsto_max_zero_iff.2 fun ε hε => ?_)
  filter_upwards [hint (ε / 3) (by positivity), hext (ε / 3) (by positivity),
    frame_lower h seq hp hr (show 0 < ε / 3 by positivity)] with k h1 h2 hop
  have hq := Row5SineDiagonalization.card_zmod_mod_four (seq.p k) (seq.mod_four k)
  have hu := chartTwoCopyEnergy_le hq (seq.clique k) chartShift b
  have hsplit := chartTwoCopyEnergy_eq_split hq (seq.clique k) chartShift
  simp only [compressed, ← chartOperatorForm_eq_normTrace] at hop
  simp only at h1 h2 ⊢
  linarith

theorem row9_of_bulkTail
    (h : BulkTail (negativeSandwich WeightedInverse.weighted WeightedTree.b')) :
    paleyCliqueConst < ((65785 / 100000 : ℝ) : EReal) :=
  row9_of_frameCorrection (frameCorrection_of_bulkTail (by norm_num) h)

theorem row11_of_bulkTail (h : BulkTail (negativeSandwich semiweight Degree8.b')) :
    paleyCliqueConst < ((63299 / 100000 : ℝ) : EReal) :=
  row11_of_frameCorrection (frameCorrection_of_bulkTail (by norm_num) h)

theorem row12_of_bulkTail {b : ℝ} (h : BulkTail (compressed b)) :
    paleyCliqueConst < ((5 / 8 : ℝ) : EReal) :=
  row12_of_frameCorrection (frameCorrection_of_bulkTail (by norm_num) h)

/-- The count and magnitude bounds may depend on the fixed cutoff. -/
def BoundedOutliers (A : Family) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (m : ℕ) (M : ℝ), ∀ᶠ q in atTop, ∀ [Fact q.Prime], q % 4 = 1 →
    ∃ h : (A q).IsHermitian, ∃ s : Finset (localSet (ZMod q)), s.card ≤ m ∧
      (∀ i, h.eigenvalues i < -ε → i ∈ s) ∧ ∀ i ∈ s, -M ≤ h.eigenvalues i

private theorem tail_sum {ι : Type} [Fintype ι] {x : ι → ℝ} {ε M : ℝ}
    (hε : 0 < ε) {s : Finset ι} (hs : ∀ i, x i < -ε → i ∈ s)
    (hb : ∀ i ∈ s, -M ≤ x i) :
    ∑ i, tailFun ε (x i) ^ 2 ≤ s.card * M ^ 2 := by
  rw [← Finset.sum_subset (Finset.subset_univ s) (f := fun i => tailFun ε (x i) ^ 2)
    (fun i _ hi => by simp [tailFun, mt (hs i) hi])]
  calc
    _ ≤ ∑ _i ∈ s, M ^ 2 := by
      refine Finset.sum_le_sum fun i hi => ?_
      unfold tailFun
      split_ifs with h
      · exact pow_le_pow_left₀ (by linarith) (by linarith [hb i hi]) _
      · simpa using sq_nonneg M
    _ = _ := by simp

theorem bulkTail_of_boundedOutliers {A : Family} (h : BoundedOutliers A) : BulkTail A := by
  intro ε hε δ hδ
  obtain ⟨m, M, hm⟩ := h ε hε
  have ht : Tendsto (fun q : ℕ => Real.log q / (q : ℝ) * (8 * (m : ℝ) * M ^ 2))
      atTop (𝓝 0) := by
    simpa using (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).mul_const (8 * (m : ℝ) * M ^ 2)
  filter_upwards [hm, eventually_ge_atTop 10, ht.eventually (ge_mem_nhds hδ)] with q hq hn hd
  intro inst h4
  obtain ⟨ha, s, hcard, hs, hb⟩ := hq h4
  refine ⟨ha, ?_⟩
  let n := Fintype.card (localSet (ZMod q))
  have hnq : q ≤ 8 * n := by
    have he := four_mul_card_localSet (Row5SineDiagonalization.card_zmod_mod_four q h4)
    rw [ZMod.card] at he
    unfold n
    rw [Fintype.card_coe]
    omega
  have hn0 : 0 < n := by omega
  have hl := Real.log_nonneg (show (1 : ℝ) ≤ q by exact_mod_cast (by omega : 1 ≤ q))
  have hi : (n : ℝ)⁻¹ ≤ 8 / (q : ℝ) := by
    rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast hnq
  rw [normTrace_tailPart_sq]
  apply le_trans _ hd
  calc
    _ ≤ Real.log q * ((n : ℝ)⁻¹ * (s.card * M ^ 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (tail_sum hε hs hb)
        (by positivity)) hl
    _ ≤ Real.log q * (8 / (q : ℝ) * (m * M ^ 2)) := by gcongr
    _ = _ := by ring

theorem row12_of_boundedOutliers {b : ℝ} (h : BoundedOutliers (compressed b)) :
    paleyCliqueConst < ((5 / 8 : ℝ) : EReal) :=
  row12_of_bulkTail (bulkTail_of_boundedOutliers h)

end Paley.FreeProb.Rows9And11And12OutlierSectorBridge
