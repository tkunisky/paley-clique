/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.FreeProb.Row12GrowingShiftedMomentsBridge

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.FreeProb.Row12QuantitativeDegreeTransferBridge

open Filter Topology Matrix Real
open Paley.Tree FiveFaceCliqueBridge TwoCopiesRowLimitBridge CliqueFrameArithmeticBridge
open Row12TwoCopyOperatorBridge Row12SpectralTailAndAnchorBridge
open Row12IndependentMarkBridge Row12DistinctTripleRepair

def squareOrder (p : ℕ) : ℕ := 2 * ⌈Real.log (p : ℝ) ^ 2⌉₊

def logOrder (T : ℝ) (p : ℕ) : ℕ := 2 * ⌈T * Real.log (p : ℝ)⌉₊

private theorem log_top : Tendsto (fun p : ℕ => Real.log p) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem tendsto_dimension_root :
    Tendsto (fun p : ℕ => (p : ℝ) ^ (1 / (squareOrder p : ℝ))) atTop (𝓝 1) := by
  have h : Tendsto (fun p : ℕ => Real.log p / (squareOrder p : ℝ)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      log_top.inv_tendsto_atTop ?_ ?_
    · filter_upwards [log_top.eventually (eventually_gt_atTop 0)] with p hp
      exact div_nonneg hp.le (by positivity)
    filter_upwards [log_top.eventually (eventually_gt_atTop 0)] with p hp
    have hk : Real.log p ^ 2 ≤ (squareOrder p : ℝ) := by
      unfold squareOrder
      push_cast
      linarith [Nat.le_ceil (Real.log p ^ 2), sq_nonneg (Real.log p)]
    rw [Pi.inv_apply, ← one_div, div_le_div_iff₀ ((sq_pos_of_pos hp).trans_le hk) hp]
    simpa [sq] using hk
  conv_rhs => rw [← Real.exp_zero]
  refine h.rexp.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with p hp
  rw [Real.rpow_def_of_pos (by positivity), mul_one_div]

/-- The full trace loses a divergent factor here. The clique frame argument instead
controls a weighted tail with only a logarithmic loss. -/
theorem tendsto_logLog_dimension_root {T : ℝ} (hT : 0 < T) :
    Tendsto (fun p : ℕ => (p : ℝ) ^ (1 / ((2 * llExp T p : ℕ) : ℝ))) atTop atTop := by
  have h : Tendsto (fun p : ℕ => ((2 * llExp T p : ℕ) : ℝ) / Real.log p)
      atTop (𝓝[>] 0) := by
    have hl : Tendsto (fun p : ℕ => Real.log (Real.log p) / Real.log p) atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp log_top
    have hu := ((hl.const_mul T).add log_top.inv_tendsto_atTop).const_mul 2
    simp only [mul_zero, zero_add] at hu
    have hp := log_top.eventually (eventually_gt_atTop 1)
    have hpos : ∀ᶠ p : ℕ in atTop, 0 < ((2 * llExp T p : ℕ) : ℝ) / Real.log p := by
      filter_upwards [hp] with p h1
      have hk : 0 < llExp T p := Nat.ceil_pos.mpr (mul_pos hT (Real.log_pos h1))
      exact div_pos (by positivity) (zero_lt_one.trans h1)
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hu (hpos.mono fun _ h => h.le) ?_, hpos⟩
    filter_upwards [hp] with p h1
    unfold llExp
    push_cast
    rw [Pi.inv_apply, ← mul_div_assoc, ← one_div, ← add_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by
      linarith [Nat.ceil_lt_add_one (mul_pos hT (Real.log_pos h1)).le]) (by linarith)
  refine (Real.tendsto_exp_atTop.comp h.inv_tendsto_nhdsGT_zero).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with p hp
  simp only [Function.comp_apply, Pi.inv_apply, inv_div, Real.rpow_def_of_pos
    (by positivity : 0 < (p : ℝ)), mul_one_div]

/-- The actual chart dimension for admissible primes has the same obstruction. -/
theorem tendsto_chart_logLog_root {T : ℝ} (hT : 0 < T) :
    Tendsto (fun p : ℕ => (((p - 5) / 4 : ℕ) : ℝ) ^
      (1 / ((2 * llExp T p : ℕ) : ℝ))) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_
    (Real.tendsto_sqrt_atTop.comp (tendsto_logLog_dimension_root hT))
  filter_upwards [eventually_ge_atTop 64] with p hp
  have hd : (p : ℝ) ≤ 8 * (((p - 5) / 4 : ℕ) : ℝ) := by exact_mod_cast (show
    p ≤ 8 * ((p - 5) / 4) by omega)
  have hh : (8 : ℝ) ≤ (((p - 5) / 4 : ℕ) : ℝ) := by
    exact_mod_cast (show 8 ≤ (p - 5) / 4 by omega)
  have hs : Real.sqrt p ≤ (((p - 5) / 4 : ℕ) : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  simp only [Function.comp_apply, Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg _)]
  rw [mul_comm, Real.rpow_mul (by positivity), ← Real.sqrt_eq_rpow]
  exact Real.rpow_le_rpow (by positivity) hs (by positivity)

/-- At the order used by the weighted tail argument, every fixed base works. -/
theorem exponential_error_vanishes_at_logLog_order (C : ℝ) {T : ℝ} (hT : 0 < T) :
    Tendsto (fun p : ℕ => C ^ (2 * llExp T p) / Real.sqrt p) atTop (𝓝 0) := by
  let c := max |C| 1
  have hl := ((isLittleO_log_rpow_rpow_atTop (2 * Real.log c * T)
    (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero.const_mul
    (c ^ 2)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  rw [mul_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
    (Eventually.of_forall fun p => div_nonneg ((even_two_mul _).pow_nonneg _)
      (Real.sqrt_nonneg _)) ?_
  filter_upwards [log_top.eventually (eventually_gt_atTop 1)] with p hp
  simp only [Function.comp_apply, ← Real.sqrt_eq_rpow, ← mul_div_assoc]
  rw [← (even_two_mul (llExp T p)).pow_abs]
  exact div_le_div_of_nonneg_right ((pow_le_pow_left₀ (abs_nonneg C) (le_max_left _ _) _).trans
    (pow_llExp_le_rpow (le_max_right _ _) hT.le hp)) (Real.sqrt_nonneg _)

/-- Absolute decay at logarithmic order requires a small coefficient for bases
above one. The spectral transfer below does not require absolute decay. -/
theorem exponential_error_vanishes_at_log_order {C T : ℝ} (hc : 1 ≤ C) (ht : 0 < T)
    (h : 2 * Real.log C * T < 1 / 2) :
    Tendsto (fun p : ℕ => C ^ logOrder T p / Real.sqrt p) atTop (𝓝 0) := by
  have hl := ((tendsto_rpow_neg_atTop (sub_pos.mpr h)).const_mul (C ^ 2)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  rw [mul_zero] at hl
  have hc' := zero_le_one.trans hc
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
    (Eventually.of_forall fun _ => by positivity) ?_
  filter_upwards [eventually_gt_atTop 1] with p hp
  have hp' : 1 < (p : ℝ) := by exact_mod_cast hp
  have hu := pow_llExp_le_rpow hc ht.le
    (show 1 < Real.log (Real.exp p) by rwa [Real.log_exp])
  unfold llExp at hu
  rw [Real.log_exp] at hu
  simp only [Function.comp_apply, neg_sub, Real.rpow_sub (zero_lt_one.trans hp'),
    ← Real.sqrt_eq_rpow, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hu (Real.sqrt_nonneg _)

private theorem root_bound {d p R x : ℝ} {k : ℕ} (hk : k ≠ 0)
    (hd : 0 ≤ d) (hp : 0 ≤ p) (hr : 0 ≤ R) (hx : 0 ≤ x)
    (h : d * x ≤ p ^ 2 * R ^ k) :
    (d * x) ^ (1 / (k : ℝ)) ≤ (p ^ (1 / (k : ℝ))) ^ 2 * R := by
  refine (Real.rpow_le_rpow (mul_nonneg hd hx) h (by positivity)).trans_eq ?_
  rw [one_div, Real.mul_rpow (by positivity) (by positivity),
    Real.pow_rpow_inv_natCast hr hk, sq, sq, Real.mul_rpow hp hp]

private theorem envelope {M B C β : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hβ : 0 ≤ β) {p d : ℕ} (hd : d ≤ p) (hp : 1 + C ≤ (p : ℝ))
    {k : ℕ} (hk : k ≠ 0) :
    ((d : ℝ) * (M ^ k + C * B ^ k / (p : ℝ) ^ β)) ^ (1 / (k : ℝ)) ≤
      ((p : ℝ) ^ (1 / (k : ℝ))) ^ 2 * max M B := by
  have hr : 0 ≤ max M B := le_max_of_le_left hM
  refine root_bound hk (by positivity) (by positivity) hr (by positivity) ?_
  have he := div_le_self (by positivity : 0 ≤ C * B ^ k)
    (Real.one_le_rpow (by linarith : 1 ≤ (p : ℝ)) hβ)
  calc
    _ ≤ (p : ℝ) * ((max M B) ^ k + C * (max M B) ^ k) := by
      exact mul_le_mul (by exact_mod_cast hd) (add_le_add
        (pow_le_pow_left₀ hM (le_max_left _ _) _) (he.trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB (le_max_right _ _) _) hC)))
        (by positivity) (by positivity)
    _ = (p : ℝ) * (1 + C) * max M B ^ k := by ring
    _ ≤ _ := by rw [sq]; gcongr

private theorem limit_bound (R : ℝ) :
    Tendsto (fun p : ℕ => ((p : ℝ) ^ (1 / (squareOrder p : ℝ))) ^ 2 * R)
      atTop (𝓝 R) := by
  simpa using (tendsto_dimension_root.pow 2).mul_const R

private theorem square_pos {p : ℕ} (hp : 1 < p) : 0 < squareOrder p :=
  Nat.mul_pos (by decide) (Nat.ceil_pos.mpr (sq_pos_of_pos
    (Real.log_pos (by exact_mod_cast hp))))

theorem limsup_exponential_root {M B C β : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hC : 0 ≤ C) (hβ : 0 ≤ β) {d : ℕ → ℕ} (hd : ∀ p, d p ≤ p) :
    limsup (fun p : ℕ => ((d p : ℝ) * (M ^ squareOrder p +
      C * B ^ squareOrder p / (p : ℝ) ^ β)) ^ (1 / (squareOrder p : ℝ))) atTop ≤
      max M B := by
  have hl := limit_bound (max M B)
  refine le_trans (limsup_le_limsup ?_ (isCoboundedUnder_le_of_le atTop
    (x := 0) (fun _ => by positivity)) hl.isBoundedUnder_le) hl.limsup_eq.le
  filter_upwards [eventually_gt_atTop 1, tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (1 + C))] with p hp hc
  exact envelope hM hB hC hβ (hd p) hc (square_pos hp).ne'

/-- A sufficient coefficient allowing a factor of two in the trace bound. -/
def slackCoeff (M δ : ℝ) : ℝ := 1 / Real.log ((M + δ) / (M + δ / 2))

private theorem slack_root {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ) {p : ℕ} (hp : 1 < p) :
    let k := logOrder (slackCoeff M δ) p
    0 < k ∧ ((p : ℝ) ^ (1 / (k : ℝ))) ^ 2 * (M + δ / 2) ≤ M + δ := by
  let r := (M + δ) / (M + δ / 2)
  have hr : 1 < r := (one_lt_div (by positivity)).mpr (by linarith)
  have hl := Real.log_pos hr
  have hp' : 1 < (p : ℝ) := by exact_mod_cast hp
  have ht : 0 < slackCoeff M δ := one_div_pos.mpr hl
  let k := logOrder (slackCoeff M δ) p
  have hk : 0 < k := Nat.mul_pos (by decide)
    (Nat.ceil_pos.mpr (mul_pos ht (Real.log_pos hp')))
  refine ⟨hk, (le_div_iff₀ (by positivity : 0 < M + δ / 2)).mp ?_⟩
  change ((p : ℝ) ^ (1 / (k : ℝ))) ^ 2 ≤ r
  rw [Real.rpow_def_of_pos (by linarith), ← Real.exp_natCast_mul, ← Real.le_log_iff_exp_le
    (by linarith : 0 < r), mul_one_div, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  have hc := Nat.le_ceil (slackCoeff M δ * Real.log p)
  change 1 / Real.log r * Real.log p ≤ _ at hc
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hl] at hc
  unfold k logOrder
  push_cast
  unfold slackCoeff at *
  unfold r at *
  linarith

theorem dimension_slack {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ) {d p : ℕ}
    (hp : 1 < p) (hd : d ≤ p) :
    (d : ℝ) ^ (1 / (logOrder (slackCoeff M δ) p : ℝ)) * M ≤ M + δ / 2 := by
  let z := (p : ℝ) ^ (1 / (logOrder (slackCoeff M δ) p : ℝ))
  have hz : 1 ≤ z := Real.one_le_rpow (by exact_mod_cast hp.le) (by positivity)
  refine (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity)
    (by exact_mod_cast hd : (d : ℝ) ≤ p) (by positivity)) hM).trans ?_
  have hh : z ^ 2 * (M + δ / 2) ≤ M + δ := (slack_root hM hδ hp).2
  have hz' : z ≤ z ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hz' hM]

section Spectrum

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}

/-- Bound every shifted eigenvalue, including the negative edge. -/
theorem shifted_edge (hA : A.IsHermitian) {s x : ℝ} {k : ℕ} (hk : 0 < k)
    (he : Even k) (hx : 0 ≤ x) (hm : normTrace ((s • 1 - A) ^ k) ≤ x) (i : ι) :
    |s - hA.eigenvalues i| ≤ ((Fintype.card ι : ℝ) * x) ^ (1 / (k : ℝ)) := by
  rw [normTrace_shift_pow hA] at hm
  have : Nonempty ι := ⟨i⟩
  rw [inv_mul_le_iff₀ (by positivity : 0 < (Fintype.card ι : ℝ))] at hm
  apply le_of_pow_le_pow_left₀ hk.ne' (by positivity)
  rw [one_div, Real.rpow_inv_natCast_pow (by positivity) hk.ne', he.pow_abs]
  exact (Finset.single_le_sum (f := fun j => (s - hA.eigenvalues j) ^ k)
    (fun j _ => he.pow_nonneg _) (Finset.mem_univ i)).trans hm

theorem log_edge (hA : A.IsHermitian) {s M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ)
    {p : ℕ} (hp : 1 < p) (hd : Fintype.card ι ≤ p)
    (hm : let k := logOrder (slackCoeff M δ) p
          normTrace ((s • 1 - A) ^ k) ≤ M ^ k + (M + δ / 2) ^ k) (i : ι) :
    |s - hA.eigenvalues i| ≤ M + δ := by
  let k := logOrder (slackCoeff M δ) p
  obtain ⟨hk, h⟩ := slack_root hM hδ hp
  refine (shifted_edge hA hk (even_two_mul _) (by positivity) hm i).trans
    ((root_bound hk.ne' (by positivity) (by positivity) (by positivity) (by positivity) ?_).trans h)
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have he := pow_le_pow_left₀ hM (by linarith : M ≤ M + δ / 2) k
  calc
    _ ≤ (p : ℝ) * (2 * (M + δ / 2) ^ k) :=
      mul_le_mul (by exact_mod_cast hd) (by linarith) (by positivity) (by positivity)
    _ ≤ _ := by rw [sq, ← mul_assoc]; gcongr

end Spectrum
/-- The shift and model radius are independent. The conclusion is uniform over
all eigenvalues and all sufficiently large admissible primes. -/
def Edge (b s R : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], ∀ hp : p % 4 = 1,
    ∀ i, |s - (chartCompressed_isHermitian (Row5SineDiagonalization.card_zmod_mod_four p hp)
      chartShift b).eigenvalues i| ≤ R + ε

/-- Along any sequence of admissible primes, take the maximum absolute shifted
eigenvalue. The same bound holds for any choice of eigenvalue. -/
theorem Edge.limsup_le {b s R : ℝ} (h : Edge b s R) {p : ℕ → ℕ}
    (ht : Tendsto p atTop atTop) (hp : ∀ n, Fact (p n).Prime)
    (h4 : ∀ n, p n % 4 = 1) {r : ℕ → ℝ}
    (hr : ∀ n, letI := hp n
      r n ∈ Set.range fun i => |s - (chartCompressed_isHermitian
        (Row5SineDiagonalization.card_zmod_mod_four (p n) (h4 n)) chartShift b).eigenvalues i|) :
    limsup r atTop ≤ R := by
  have : ∀ n, Fact (p n).Prime := hp
  refine le_of_forall_pos_le_add fun ε hε => limsup_le_of_le
    (isCoboundedUnder_le_of_le atTop (x := 0) ?_) ?_
  · intro n
    obtain ⟨i, hi⟩ := hr n
    exact hi ▸ abs_nonneg _
  filter_upwards [ht.eventually (h ε hε)] with n hn
  obtain ⟨i, hi⟩ := hr n
  exact hi ▸ hn (h4 n) i

private theorem card_le (p : ℕ) [Fact p.Prime] :
    Fintype.card (Spectral.localSet (ZMod p)) ≤ p := by
  rw [Fintype.card_coe]
  exact (Finset.card_le_univ _).trans_eq (ZMod.card p)

def moment (b s : ℝ) (p : ℕ) [Fact p.Prime] (k : ℕ) : ℝ :=
  normTrace ((s • (1 : ChartMat (ZMod p)) - chartCompressed chartShift b) ^ k)

theorem edge_of_exponential_error {b s M B C β : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hC : 0 ≤ C) (hβ : 0 ≤ β)
    (hm : ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], p % 4 = 1 →
      moment b s p (squareOrder p) ≤ M ^ squareOrder p +
        C * B ^ squareOrder p / (p : ℝ) ^ β) :
    Edge b s (max M B) := by
  intro ε hε
  filter_upwards [hm, eventually_gt_atTop 1, tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (1 + C)), (limit_bound (max M B)).eventually
    (ge_mem_nhds (lt_add_of_pos_right _ hε))] with p hm' hp hc ht
  intro _ hp4 i
  have ha := chartCompressed_isHermitian (Row5SineDiagonalization.card_zmod_mod_four p hp4)
    chartShift b
  have hk := square_pos hp
  exact (shifted_edge ha hk (even_two_mul _) (by positivity) (hm' hp4) i).trans
    ((envelope hM hB hC hβ (card_le p) hc hk.ne').trans ht)

/-- A uniform bound for every shifted eigenvalue gives the required lower bound
for the compressed operator. The frame has normalized trace one. -/
theorem row12_of_edge {b s R : ℝ} (hr : R ≤ s) (h : Edge b s R) :
    paleyCliqueConst < ((5 / 8 : ℝ) : EReal) := by
  by_contra! hle
  obtain ⟨seq, -, hp_top, hratio⟩ :=
    Higher.SignedChainBridge.exists_primeCliqueSeq_of_le_paleyCliqueConst (by norm_num) hle
  have : ∀ k, Fact (seq.p k).Prime := seq.prime
  have hint := eventually_finiteInteriorEnergy_le seq hp_top hratio
  have hext := eventually_cleanFiniteExteriorEnergy_le seq hp_top hratio
  refine fiveEighths_no_primeCliqueSeq_of_cleanEnergy seq hp_top hratio
    (tendsto_max_zero_iff.2 fun ε hε => ?_)
  filter_upwards [hint (ε / 3) (by positivity), hext (ε / 3) (by positivity),
    hp_top.eventually (h (ε / 3) (by positivity)),
    seq.card_tendsto.eventually (eventually_ge_atTop 5)] with k h1 h2 he hn
  have hq := Row5SineDiagonalization.card_zmod_mod_four (seq.p k) (seq.mod_four k)
  have ha := chartCompressed_isHermitian hq chartShift b
  have hpos : (chartCompressed (K := ZMod (seq.p k)) chartShift b + (ε / 3) • 1 +
      (0 : ChartMat (ZMod (seq.p k)))).PosSemidef := by
    have hs : (specFun ha (id + fun _ => ε / 3)).PosSemidef := by
      apply specFun_posSemidef
      intro i
      simp only [Pi.add_apply, id_eq]
      have hi : |s - ha.eigenvalues i| ≤ R + ε / 3 := he (seq.mod_four k) i
      linarith [(abs_le.mp hi).2]
    rw [specFun_add, specFun_id, specFun_const] at hs
    rwa [add_zero]
  have hop := neg_sub_sqrt_le_chartOperatorForm hq (seq.clique k) hn
    (show (0 : ChartMat (ZMod (seq.p k))).IsSymm from by simp [Matrix.IsSymm]) hpos
  simp [normTrace] at hop
  have hle := chartTwoCopyEnergy_le hq (seq.clique k) chartShift b
  have hsplit := chartTwoCopyEnergy_eq_split hq (seq.clique k) chartShift
  simp only at h1 h2 ⊢
  linarith

theorem row12_of_exponential_error_base_le {b s M B C β : ℝ} (hM : 0 ≤ M)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hβ : 0 ≤ β) (hb : B ≤ M) (hs : M ≤ s)
    (hm : ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], p % 4 = 1 →
      moment b s p (squareOrder p) ≤ M ^ squareOrder p +
        C * B ^ squareOrder p / (p : ℝ) ^ β) :
    paleyCliqueConst < ((5 / 8 : ℝ) : EReal) :=
  row12_of_edge (max_le hs (hb.trans hs)) (edge_of_exponential_error hM hB hC hβ hm)

theorem row12_of_log_error {b s M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ) (hs : M + δ ≤ s)
    (hm : ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], p % 4 = 1 →
      let k := logOrder (slackCoeff M δ) p
      moment b s p k ≤ M ^ k + (M + δ / 2) ^ k) :
    paleyCliqueConst < ((5 / 8 : ℝ) : EReal) := by
  refine row12_of_edge (b := b) hs fun ε hε => ?_
  filter_upwards [hm, eventually_gt_atTop 1] with p hm' hp
  intro _ hp4 i
  have ha := chartCompressed_isHermitian (Row5SineDiagonalization.card_zmod_mod_four p hp4)
    chartShift b
  exact (log_edge ha hM hδ hp (card_le p) (hm' hp4) i).trans (le_add_of_nonneg_right hε.le)

end Paley.FreeProb.Row12QuantitativeDegreeTransferBridge

end
