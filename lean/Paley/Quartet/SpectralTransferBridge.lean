/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Spectral.DoublyLogTransfer
public import Paley.Quartet.SpectralForcing
public import Paley.Quartet.AsymptoticForcing
public import Paley.Quartet.PairChartMixed
import Paley.Arithmetic.LegendreHasse

/-!
# Spectral transfer for the quartet forcing operator

The compression acts on the whole local space. The shift in `forcingCount` acts only on
the image of the sign projection. We compare the two counts by inclusion of spectral
subspaces, then transfer trace estimates along primes congruent to one modulo four.
-/

public section

namespace Paley.Quartet

open Spectral Matrix Filter Finset
open scoped Matrix Topology

section Matrices

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M Y P : Matrix ι ι ℝ}

theorem trace_eq_sum_eigenvalues (hM : M.IsHermitian) :
    M.trace = ∑ i, hM.eigenvalues i := by
  simpa using hM.trace_eq_sum_eigenvalues

theorem trace_pow_eq_sum_eigenvalues (hM : M.IsHermitian) (j : ℕ) :
    (M ^ j).trace = ∑ i, hM.eigenvalues i ^ j := by
  conv_lhs => rw [hM.spectral_theorem, ← map_pow, Unitary.conjStarAlgAut_apply,
    trace_mul_cycle]
  simp [diagonal_pow, trace_diagonal]

private lemma mem_spectral_span (hM : M.IsHermitian) (h a : ℝ) (ha : h ≤ a)
    (v : EuclideanSpace ℝ ι) (hv : M *ᵥ ⇑v = a • ⇑v) :
    v ∈ Submodule.span ℝ (Set.range fun i : {i // h ≤ hM.eigenvalues i} =>
      hM.eigenvectorBasis i) := by
  rw [← hM.eigenvectorBasis.sum_repr v]
  refine Submodule.sum_mem _ fun i _ => ?_
  by_cases hi : h ≤ hM.eigenvalues i
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
  have hs : Mᵀ = M := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact hM.eq
  have he : (a - hM.eigenvalues i) * (⇑v ⬝ᵥ ⇑(hM.eigenvectorBasis i)) = 0 := by
    rw [sub_mul, ← smul_eq_mul, ← smul_dotProduct, ← hv, ← smul_eq_mul,
      ← dotProduct_smul, ← hM.mulVec_eigenvectorBasis, dotProduct_mulVec,
      ← mulVec_transpose, hs, sub_self]
  have hz := (mul_eq_zero.mp he).resolve_left
    (sub_ne_zero.mpr (ne_of_gt ((lt_of_not_ge hi).trans_le ha)))
  rw [OrthonormalBasis.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, hz, zero_smul]
  exact Submodule.zero_mem _

/-- A positive eigenvector of the shifted compression belongs to the range of `P`.
It therefore has eigenvalue strictly above `h` for the unshifted compression. -/
theorem forcingCount_le_card_eigenvalues (hY : Y.IsSymm) (hP : P.IsSymm)
    (hid : P * P = P) (hM : (P * Y * P).IsHermitian) (h : ℝ) :
    forcingCount hY hP h ≤ #{i | h ≤ hM.eigenvalues i} := by
  let B := P * (Y - h • (1 : Matrix ι ι ℝ)) * P
  have hB : B.IsHermitian := compression_hermitian hY hP h
  let S := {i // 0 < hB.eigenvalues i}
  let T := {i // h ≤ hM.eigenvalues i}
  change #{i | 0 < hB.eigenvalues i} ≤ _
  rw [← Fintype.card_subtype, ← Fintype.card_subtype,
    ← finrank_span_eq_card (hB.eigenvectorBasis.orthonormal.linearIndependent.comp
      (Subtype.val : S → ι) Subtype.val_injective),
    ← finrank_span_eq_card (hM.eigenvectorBasis.orthonormal.linearIndependent.comp
      (Subtype.val : T → ι) Subtype.val_injective)]
  apply Submodule.finrank_mono
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i, rfl⟩
  let v := hB.eigenvectorBasis i
  have hv : B *ᵥ ⇑v = hB.eigenvalues i • ⇑v := hB.mulVec_eigenvectorBasis i
  have hpv : P *ᵥ ⇑v = ⇑v := by
    have hp : P * B = B := by unfold B; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hid]
    apply smul_right_injective (ι → ℝ) i.property.ne'
    dsimp only
    rw [← mulVec_smul, ← hv, mulVec_mulVec, hp]
  refine mem_spectral_span hM h (hB.eigenvalues i + h) (le_add_of_nonneg_left i.property.le) v ?_
  have he : B = P * Y * P - h • P := by
    unfold B
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.sub_mul, Matrix.smul_mul, hid]
  conv_lhs at hv => rw [he, sub_mulVec, smul_mulVec, hpv]
  rw [add_smul, ← hv, sub_add_cancel]

end Matrices

variable {b lam gam eta l e : ℝ}

/-- Sign compression, extended by zero on the orthogonal complement. -/
@[expose] noncomputable def signOp (b lam gam eta : ℝ) (p : ℕ) [Fact p.Prime] :
    Matrix (localSet (ZMod p)) (localSet (ZMod p)) ℝ :=
  signProj (ZMod p) * forcingY (ZMod p) b lam gam eta * signProj (ZMod p)

theorem signOp_isHermitian {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1) :
    (signOp b lam gam eta p).IsHermitian := by
  have hq : Fintype.card (ZMod p) % 4 = 1 := by simpa [ZMod.card] using hp
  simpa [signOp] using compression_hermitian (forcingY_isSymm hq b lam gam eta)
    signProj_isSymm 0

theorem signSpace_trace_pow_eq_sum_eigenvalues {p : ℕ} [Fact p.Prime]
    (hp : p % 4 = 1) (j : ℕ) :
    ((signOp b lam gam eta p) ^ j).trace =
      ∑ i, (signOp_isHermitian (b := b) (lam := lam) (gam := gam) (eta := eta) hp).eigenvalues i
        ^ j :=
  trace_pow_eq_sum_eigenvalues (signOp_isHermitian hp) j

open Polynomial in
/-- The moment tests used by `doublyLog_moment_transfer`. Every probability law on
`[l,e]` satisfies these inequalities since the Chebyshev squares are bounded by one. -/
@[expose] def IntervalMomentTests (l e : ℝ) (M : ℕ → ℝ) : Prop :=
  M 0 = 1 ∧ ∀ n : ℕ,
    let m := (l + e) / 2
    let R := (e - l) / 2
    let L : ℝ[X] := C (1 / R) * (X - C m)
    let Q := ((Chebyshev.T ℝ (n : ℤ)).comp L) ^ 2
    ∑ j ∈ range (2 * n + 1), Q.coeff j * M j ≤ 1

open Polynomial in
/-- A normalized functional positive on polynomials nonnegative on `[a,c]` supplies
the tests on any enclosing interval. For a sign law one may take `l = min a 0` and
`e = max c 0` before mixing with the atom at zero. -/
theorem IntervalMomentTests.of_positive {a c : ℝ} (hle : l < e) (hla : l ≤ a) (hce : c ≤ e)
    (φ : ℝ[X] →ₗ[ℝ] ℝ) (hφ : φ 1 = 1)
    (hpos : ∀ Q : ℝ[X], (∀ x ∈ Set.Icc a c, 0 ≤ Q.eval x) → 0 ≤ φ Q) :
    IntervalMomentTests l e (fun j => φ (X ^ j)) := by
  refine ⟨by simpa using hφ, fun n => ?_⟩
  let m := (l + e) / 2
  let R := (e - l) / 2
  let L : ℝ[X] := C (1 / R) * (X - C m)
  let T := (Chebyshev.T ℝ (n : ℤ)).comp L
  let Q := T ^ 2
  have hL : L.natDegree ≤ 1 := by
    refine natDegree_mul_le.trans ?_
    simp
  have hT : T.natDegree ≤ n := by
    refine natDegree_comp_le.trans ?_
    rw [Chebyshev.natDegree_T, Int.natAbs_natCast]
    exact (Nat.mul_le_mul_left n hL).trans_eq (mul_one _)
  have hQ : Q.natDegree < 2 * n + 1 :=
    Nat.lt_succ_of_le (natDegree_pow_le.trans (Nat.mul_le_mul_left _ hT))
  have hb : 0 ≤ φ (1 - Q) := by
    apply hpos
    intro x hx
    have hxl := hla.trans hx.1
    have hxe := hx.2.trans hce
    have hr : 0 < R := by unfold R; linarith
    have heval : L.eval x = (x - m) / R := by simp [L]; ring
    have h1 : -1 ≤ L.eval x := by rw [heval, le_div_iff₀ hr]; unfold m R; linarith
    have h2 : L.eval x ≤ 1 := by rw [heval, div_le_iff₀ hr]; unfold m R; linarith
    simp only [Q, T, eval_sub, eval_one, eval_pow, eval_comp, sub_nonneg]
    simpa using pow_le_pow_left₀ (abs_nonneg _)
      (abs_chebyshev_T_eval_le_one n h1 h2) 2
  rw [map_sub, hφ, sub_nonneg] at hb
  conv_lhs at hb => rw [Q.as_sum_range_C_mul_X_pow' hQ]
  simp only [map_sum, C_mul', map_smul, smul_eq_mul] at hb
  exact hb

/-- The scale is one for the ambient normalized trace and six for normalization
by one sixth of the local dimension. The constants can depend on the degree cutoff. -/
@[expose] def ScaledSignMoments (s b lam gam eta l e : ℝ) : Prop :=
  l < e ∧ ∃ M : ℕ → ℝ, IntervalMomentTests l e M ∧
    ∀ K : ℝ, 0 < K → ∃ C : ℝ, 0 < C ∧ ∃ A : ℝ, 0 < A ∧
      ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N ≤ p → p % 4 = 1 →
        ∀ j : ℕ, 1 ≤ j → (j : ℝ) ≤ K * Real.log (Real.log p) →
          |s * (((signOp b lam gam eta p) ^ j).trace / (localSet (ZMod p)).card) - M j| ≤
            (p : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (C * (1 + (j : ℝ)) ^ A)

/-- Approximation of the moments of the whole compression, including its zero block. -/
@[expose] def SignSpaceMomentApprox (b lam gam eta l e : ℝ) : Prop :=
  ScaledSignMoments 1 b lam gam eta l e

/-- Approximation with the trace divided by `|D| / 6`. -/
@[expose] def SignSubspaceMomentApprox (b lam gam eta l e : ℝ) : Prop :=
  ScaledSignMoments 6 b lam gam eta l e

open Polynomial in
private lemma mix_zero_tests {M : ℕ → ℝ} (ht : IntervalMomentTests l e M)
    (hle : l < e) (hl : l ≤ 0) (he : 0 ≤ e) :
    IntervalMomentTests l e (fun j => (M j + 5 * 0 ^ j) / 6) := by
  refine ⟨by norm_num [ht.1], fun n => ?_⟩
  let m := (l + e) / 2
  let R := (e - l) / 2
  let L : ℝ[X] := C (1 / R) * (X - C m)
  let Q := ((Chebyshev.T ℝ (n : ℤ)).comp L) ^ 2
  have hr : 0 < R := by unfold R; linarith
  have hx : L.eval 0 = -m / R := by simp [L]; ring
  have h1 : -1 ≤ L.eval 0 := by rw [hx, le_div_iff₀ hr]; unfold m R; linarith
  have h2 : L.eval 0 ≤ 1 := by rw [hx, div_le_iff₀ hr]; unfold m R; linarith
  have h0 : Q.coeff 0 ≤ 1 := by
    rw [coeff_zero_eq_eval_zero]
    simp only [Q, eval_pow, eval_comp]
    simpa using pow_le_pow_left₀ (abs_nonneg _)
      (abs_chebyshev_T_eval_le_one n h1 h2) 2
  have hs : ∑ j ∈ range (2 * n + 1), Q.coeff j * (0 : ℝ) ^ j = Q.coeff 0 := by
    rw [sum_eq_single 0]
    · simp
    · intro i _ hi; simp [zero_pow hi]
    · simp
  have ht' : ∑ j ∈ range (2 * n + 1), Q.coeff j * M j ≤ 1 := ht.2 n
  change ∑ j ∈ range (2 * n + 1), Q.coeff j * ((M j + 5 * 0 ^ j) / 6) ≤ 1
  simp_rw [← mul_div_assoc, mul_add, mul_left_comm (Q.coeff _) (5 : ℝ)]
  rw [← Finset.sum_div, sum_add_distrib, ← Finset.mul_sum, hs]
  linarith

/-- Add five parts of the atom at zero to one part of the sign law. This uses
no exact rank formula for the projection. -/
theorem SignSubspaceMomentApprox.to_full (ha : SignSubspaceMomentApprox b lam gam eta l e)
    (hl : l ≤ 0) (he : 0 ≤ e) : SignSpaceMomentApprox b lam gam eta l e := by
  obtain ⟨hle, M, ht, hm⟩ := ha
  refine ⟨hle, _, mix_zero_tests ht hle hl he, fun K hK => ?_⟩
  obtain ⟨C, hC, A, hA, N, hn⟩ := hm K hK
  refine ⟨C, hC, A, hA, N, fun p _ hp hp4 j hj hlog => ?_⟩
  have hb := hn p hp hp4 j hj hlog
  rw [zero_pow (by omega : j ≠ 0), mul_zero, add_zero, one_mul]
  refine le_trans ?_ hb
  generalize ((signOp b lam gam eta p) ^ j).trace / ((localSet (ZMod p)).card : ℝ) = t
  rw [show t - M j / 6 = (6 * t - M j) / 6 by ring, abs_div,
    abs_of_pos (by norm_num : (0 : ℝ) < 6)]
  linarith [abs_nonneg (6 * t - M j)]

private noncomputable def signEV (b lam gam eta : ℝ) (p : ℕ) [Fact p.Prime]
    (hp : p % 4 = 1) : Fin (localSet (ZMod p)).card → ℝ :=
  (signOp_isHermitian (b := b) (lam := lam) (gam := gam) (eta := eta) hp).eigenvalues ∘
    (Fintype.equivFinOfCardEq (Fintype.card_coe (localSet (ZMod p)))).symm

private lemma sum_signEV (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (j : ℕ) :
    ∑ i, (signEV b lam gam eta p hp i) ^ j = ((signOp b lam gam eta p) ^ j).trace := by
  rw [signSpace_trace_pow_eq_sum_eigenvalues hp]
  exact Equiv.sum_comp (Fintype.equivFinOfCardEq
    (Fintype.card_coe (localSet (ZMod p)))).symm (fun i =>
      (signOp_isHermitian (b := b) (lam := lam) (gam := gam) (eta := eta) hp).eigenvalues i ^ j)

private lemma count_signEV (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (h : ℝ) :
    let hq : Fintype.card (ZMod p) % 4 = 1 := by simpa [ZMod.card] using hp
    forcingCount (forcingY_isSymm hq b lam gam eta) signProj_isSymm h ≤
      #{i | h ≤ signEV b lam gam eta p hp i} := by
  intro hq
  refine (forcingCount_le_card_eigenvalues _ _ (signProj_mul_self hq)
    (signOp_isHermitian hp) h).trans_eq ?_
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr (Equiv.subtypeEquiv
    (Fintype.equivFinOfCardEq (Fintype.card_coe (localSet (ZMod p)))) (fun i => by
      simp [signEV, signOp]))

private abbrev PrimeIndex := {p : ℕ // p.Prime ∧ p % 4 = 1}

private instance primeFact (p : PrimeIndex) : Fact p.val.Prime := ⟨p.property.1⟩

private lemma edge_of_signEV
    (ht : ∀ h : ℝ, e < h → ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ p : PrimeIndex, N ≤ p.val →
      Real.log p.val * ((#{i | h ≤ signEV b lam gam eta p.val p.property.2 i} : ℝ) /
        (localSet (ZMod p.val)).card) ≤ δ) :
    SignSpaceEdgeAt b lam gam eta e := by
  intro h hh δ hδ
  obtain ⟨N, hN⟩ := ht h hh δ hδ
  refine ⟨N, fun p hp hn hp4 => ?_⟩
  refine le_trans ?_ (hN ⟨p, hp.out, hp4⟩ hn)
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (count_signEV p hp4 h)) (Nat.cast_nonneg _)) (Real.log_natCast_nonneg p)

/-- Apply the doubly logarithmic transfer theorem along the admissible primes.
At a missing index use the spectrum at a larger admissible prime. This extends the
degree range and decreases the error, and leaves the desired subsequence unchanged. -/
theorem signSpaceEdgeAt_of_moment_approx (ha : SignSpaceMomentApprox b lam gam eta l e) :
    SignSpaceEdgeAt b lam gam eta e := by
  obtain ⟨hle, M, ht, hm⟩ := ha
  apply edge_of_signEV
  intro h hh δ hδ
  by_cases hu : ∀ n : ℕ, ∃ p : PrimeIndex, n ≤ p.val
  · have hs (n : ℕ) : ∃ p : PrimeIndex, n ≤ p.val ∧
        ∀ r : PrimeIndex, r.val = n → p = r := by
      by_cases hx : ∃ p : PrimeIndex, p.val = n
      · obtain ⟨p, rfl⟩ := hx
        exact ⟨p, le_rfl, fun r hr => Subtype.ext hr.symm⟩
      obtain ⟨p, hp⟩ := hu n
      exact ⟨p, hp, fun r hr => (hx ⟨r, hr⟩).elim⟩
    choose q hq hfix using hs
    let D (p : PrimeIndex) := (localSet (ZMod p.val)).card
    let ev (p : PrimeIndex) := signEV b lam gam eta p.val p.property.2
    have hD : ∀ᶠ n : ℕ in atTop, 0 < D (q n) := by
      filter_upwards [eventually_ge_atTop 6] with n hn
      have hp := hq n
      have h4 := four_mul_card_localSet (K := ZMod (q n).val)
        (by simpa [ZMod.card] using (q n).property.2)
      rw [ZMod.card] at h4
      unfold D
      omega
    have hlim := doublyLog_moment_transfer hle hh ht.1 ht.2
      (N := fun n => D (q n)) (fun n => ev (q n)) hD
    suffices hupp : ∀ᶠ n : ℕ in atTop,
        Real.log n * ((#{i | h ≤ ev (q n) i} : ℝ) / D (q n)) ≤ δ by
      obtain ⟨N, hn⟩ := eventually_atTop.mp hupp
      refine ⟨N, fun p hp => ?_⟩
      have he := hn p.val hp
      rw [hfix p.val p rfl] at he
      exact he
    apply Tendsto.eventually_le_const hδ
    apply hlim
    intro K hK
    obtain ⟨C, hC, A, hA, N, hn⟩ := hm K hK
    refine ⟨C, hC.le, A, hA.le, ?_⟩
    filter_upwards [eventually_ge_atTop N, eventually_gt_atTop 1] with n hn' hn1 j hj hk
    have h1 : (1 : ℝ) < n := by exact_mod_cast hn1
    have hnp : (n : ℝ) ≤ (q n).val := by exact_mod_cast hq n
    have hl := Real.log_le_log (Real.log_pos h1)
      (Real.log_le_log (by linarith) hnp)
    have hb := hn (q n).val (hn'.trans (hq n)) (q n).property.2 j hj
      (hk.trans (mul_le_mul_of_nonneg_left hl hK.le))
    rw [one_mul] at hb
    dsimp only [ev, D]
    rw [sum_signEV]
    exact hb.trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos (by linarith) hnp (by norm_num)) (Real.exp_pos _).le)
  push Not at hu
  obtain ⟨N, hn⟩ := hu
  exact ⟨N, fun p hp => (hn p).not_ge hp |>.elim⟩

theorem signSpaceEdgeAt_of_subspace_moment_approx
    (ha : SignSubspaceMomentApprox b lam gam eta l e) (hl : l ≤ 0) (he : 0 ≤ e) :
    SignSpaceEdgeAt b lam gam eta e :=
  signSpaceEdgeAt_of_moment_approx (ha.to_full hl he)

section Schatten

open Polynomial

/-- The normalized Schatten norm of even order `2m`, in spectral coordinates. -/
@[expose] noncomputable def evenSchatten {ι : Type*} [Fintype ι] (v : ι → ℝ) (m : ℕ) : ℝ :=
  ((∑ i, |v i| ^ (2 * m)) / Fintype.card ι) ^ ((↑(2 * m) : ℝ)⁻¹)

/-- Polynomial functional calculus turns the spectral definition into a trace formula. -/
theorem evenSchatten_polynomial {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (Q : ℝ[X]) (m : ℕ) :
    evenSchatten (fun i => Q.eval (hM.eigenvalues i)) m =
      (((aeval M Q) ^ (2 * m)).trace / Fintype.card ι) ^ ((↑(2 * m) : ℝ)⁻¹) := by
  have hv (i : ι) : aeval hM.eigenvalues Q i = Q.eval (hM.eigenvalues i) := by
    simp
  have he : M = Unitary.conjStarAlgAut ℝ _ hM.eigenvectorUnitary
      (diagonalAlgHom ℝ hM.eigenvalues) := by
    simpa using hM.spectral_theorem
  conv_rhs =>
    rw [he, aeval_algHom_apply, aeval_algHom_apply, ← map_pow, Unitary.conjStarAlgAut_apply,
      trace_mul_cycle]
  simp [evenSchatten, diagonal_pow, trace_diagonal, hv, (even_two_mul m).pow_abs]

/-- The limsup test for one fixed self-adjoint polynomial in the definition of
`f`-strong convergence. The inputs are its eigenvalues, counted with multiplicity.
The eventual formulation works on subsequences and does not require a separate
boundedness assumption. Full polynomial convergence supplies this for every test. -/
@[expose] def IsFStrongConv {α : Type*} {ι : α → Type*} [∀ n, Fintype (ι n)]
    (F : Filter α) (v : ∀ n, ι n → ℝ) (f : α → ℝ) (L : ℝ) : Prop :=
  0 ≤ L ∧ (∀ᶠ n in F, 1 ≤ f n) ∧
    ∀ r : ℝ, L < r → ∀ᶠ n in F, evenSchatten (v n) ⌈f n⌉₊ ≤ r

private lemma schatten_markov {ι : Type*} [Fintype ι] (v : ι → ℝ)
    {m : ℕ} (hm : 0 < m) {r h : ℝ} (hh : 0 < h) (hb : evenSchatten v m ≤ r) :
    (#{i | h ≤ |v i|} : ℝ) / Fintype.card ι ≤ (r / h) ^ (2 * m) := by
  let k := 2 * m
  let S := univ.filter fun i => h ≤ |v i|
  have hs : (S.card : ℝ) * h ^ k ≤ ∑ i, |v i| ^ k := by
    calc
      _ = ∑ _i ∈ S, h ^ k := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ S, |v i| ^ k := sum_le_sum fun i hi =>
        pow_le_pow_left₀ hh.le (mem_filter.mp hi).2 k
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
  have hnn : 0 ≤ (∑ i, |v i| ^ k) / (Fintype.card ι : ℝ) := by positivity
  have hp := pow_le_pow_left₀ (Real.rpow_nonneg hnn _) hb k
  rw [Real.rpow_inv_natCast_pow hnn (by omega)] at hp
  rw [div_pow, le_div_iff₀ (by positivity), div_mul_eq_mul_div]
  exact (div_le_div_of_nonneg_right hs (Nat.cast_nonneg _)).trans hp

variable {α : Type*} {ι : α → Type*} [∀ n, Fintype (ι n)]
  {F : Filter α} {v : ∀ n, ι n → ℝ} {f : α → ℝ} {p : α → ℕ} {L h K : ℝ}

/-- For a single test the exponent must overcome one power of the logarithm.
For positive `L` the gap condition is equivalent to `1 < 2 K log (h / L)`. -/
theorem eigenvalue_fraction_o_inv_log_of_fStrong
    (hs : IsFStrongConv F v f L) (hp : Tendsto p F atTop)
    (hK : 0 < K) (hf : ∀ᶠ n in F, K * Real.log (Real.log (p n)) ≤ f n)
    (hgap : L * Real.exp (1 / (2 * K)) < h) :
    Tendsto (fun n => Real.log (p n) *
      ((#{i | h ≤ |v n i|} : ℝ) / Fintype.card (ι n))) F (𝓝 0) := by
  obtain ⟨hL, hf1, hnorm⟩ := hs
  obtain ⟨r, hLr, hr⟩ := exists_between ((lt_div_iff₀ (Real.exp_pos _)).mpr hgap)
  have hr0 := hL.trans_lt hLr
  have hh : 0 < h := lt_of_le_of_lt (by positivity) hgap
  have hlog : 1 / (2 * K) < Real.log (h / r) := by
    rw [Real.lt_log_iff_exp_lt (by positivity), lt_div_iff₀ hr0, mul_comm]
    exact (lt_div_iff₀ (Real.exp_pos _)).mp hr
  have hpos : 0 < Real.log (h / r) := lt_trans (by positivity) hlog
  have hc : 1 - 2 * K * Real.log (h / r) < 0 := by
    linarith [(div_lt_iff₀ (by positivity : 0 < 2 * K)).mp hlog]
  have hu : Tendsto (fun n => Real.log (p n)) F atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hp)
  have ht : Tendsto (fun n => Real.exp ((1 - 2 * K * Real.log (h / r)) *
      Real.log (Real.log (p n)))) F (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((Real.tendsto_log_atTop.comp hu).const_mul_atTop_of_neg hc)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · exact Eventually.of_forall fun n =>
      mul_nonneg (Real.log_natCast_nonneg _) (by positivity)
  filter_upwards [hu.eventually (eventually_gt_atTop 0), hf1, hf, hnorm r hLr]
    with n hn hn1 hfn hb
  have hm := Nat.ceil_pos.mpr (show 0 < f n by linarith)
  refine (mul_le_mul_of_nonneg_left (schatten_markov _ hm hh hb) hn.le).trans ?_
  have he : (r / h) ^ (2 * ⌈f n⌉₊) =
      Real.exp ((↑(2 * ⌈f n⌉₊) : ℝ) * -Real.log (h / r)) := by
    rw [Real.exp_natCast_mul, Real.exp_neg, Real.exp_log (by positivity), inv_div]
  rw [he, ← Real.exp_log hn, ← Real.exp_add, Real.exp_le_exp, Real.log_exp]
  push_cast
  nlinarith only [mul_le_mul_of_nonneg_right (hfn.trans (Nat.le_ceil _)) hpos.le]

/-- With the tests for all fixed powers, one fixed positive multiple of `log log p`
works for every strict threshold. This is the power argument of the paper. -/
theorem eigenvalue_fraction_o_inv_log_of_fStrong_powers
    (hs : ∀ d : ℕ, 0 < d → IsFStrongConv F (fun n i => (v n i) ^ d) f (L ^ d))
    (hp : Tendsto p F atTop) (hK : 0 < K)
    (hf : ∀ᶠ n in F, K * Real.log (Real.log (p n)) ≤ f n) (hh : L < h) :
    Tendsto (fun n => Real.log (p n) *
      ((#{i | h ≤ |v n i|} : ℝ) / Fintype.card (ι n))) F (𝓝 0) := by
  have hL : 0 ≤ L := by simpa using (hs 1 one_pos).1
  obtain ⟨r, hr, hrh⟩ := exists_between hh
  have hr0 := hL.trans_lt hr
  obtain ⟨d, hd⟩ := pow_unbounded_of_one_lt (Real.exp (1 / (2 * K)))
    ((one_lt_div hr0).mpr hrh)
  have hd0 : d ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hd
    exact hd.not_ge (Real.one_le_exp (by positivity))
  rw [div_pow, lt_div_iff₀ (by positivity), mul_comm] at hd
  have hgap := lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hL hr.le d) (Real.exp_pos _).le) hd
  have ht := eigenvalue_fraction_o_inv_log_of_fStrong (hs d (Nat.pos_of_ne_zero hd0))
    hp hK hf hgap
  simpa only [abs_pow, pow_le_pow_iff_left₀ (hL.trans hh.le) (abs_nonneg _) hd0] using ht

/-- The single-test definition written directly in terms of normalized matrix traces. -/
theorem isFStrongConv_polynomial_iff [∀ n, DecidableEq (ι n)]
    {M : ∀ n, Matrix (ι n) (ι n) ℝ} (hM : ∀ n, (M n).IsHermitian) (Q : ℝ[X]) :
    IsFStrongConv F (fun n i => Q.eval ((hM n).eigenvalues i)) f L ↔
      0 ≤ L ∧ (∀ᶠ n in F, 1 ≤ f n) ∧ ∀ r : ℝ, L < r → ∀ᶠ n in F,
        let k := 2 * ⌈f n⌉₊
        (((aeval (M n) Q) ^ k).trace / Fintype.card (ι n)) ^ ((k : ℝ)⁻¹) ≤ r := by
  simp only [IsFStrongConv, evenSchatten_polynomial]

/-- For a fixed real polynomial, limsup estimates for the traces of its powers give
the two-sided tail bound at every threshold above its limiting norm. -/
theorem eigenvalue_fraction_o_inv_log_of_polynomial_traces [∀ n, DecidableEq (ι n)]
    {M : ∀ n, Matrix (ι n) (ι n) ℝ} (hM : ∀ n, (M n).IsHermitian) (Q : ℝ[X])
    (hp : Tendsto p F atTop) (hK : 0 < K)
    (hf : ∀ᶠ n in F, K * Real.log (Real.log (p n)) ≤ f n)
    (hf1 : ∀ᶠ n in F, 1 ≤ f n) (hL : 0 ≤ L) (hh : L < h)
    (hs : ∀ d : ℕ, 0 < d → ∀ r : ℝ, L ^ d < r → ∀ᶠ n in F,
      let k := 2 * ⌈f n⌉₊
      ((((aeval (M n) Q) ^ d) ^ k).trace / Fintype.card (ι n)) ^ ((k : ℝ)⁻¹) ≤ r) :
    Tendsto (fun n => Real.log (p n) *
      ((#{i | h ≤ |Q.eval ((hM n).eigenvalues i)|} : ℝ) / Fintype.card (ι n))) F (𝓝 0) := by
  refine eigenvalue_fraction_o_inv_log_of_fStrong_powers ?_ hp hK hf hh
  intro d hd
  have ht := isFStrongConv_polynomial_iff (F := F) (f := f) (L := L ^ d) hM (Q ^ d)
  simp only [eval_pow, map_pow] at ht
  exact ht.mpr ⟨pow_nonneg hL _, hf1, hs d hd⟩

end Schatten

open Polynomial in
private lemma signEV_schatten (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (m : ℝ) (k : ℕ) :
    evenSchatten (fun i => signEV b lam gam eta p hp i - m) k =
      (((signOp b lam gam eta p - m • 1) ^ (2 * k)).trace / (localSet (ZMod p)).card) ^
        ((↑(2 * k) : ℝ)⁻¹) := by
  have hM : (signOp b lam gam eta p).IsHermitian := signOp_isHermitian hp
  have ht := evenSchatten_polynomial hM (X - C m) k
  simp only [eval_sub, eval_X, eval_C, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
    Fintype.card_coe, evenSchatten] at ht
  rw [← ht]
  unfold evenSchatten
  rw [Fintype.card_fin]
  congr 2
  exact Equiv.sum_comp (Fintype.equivFinOfCardEq
    (Fintype.card_coe (localSet (ZMod p)))).symm (fun i => |hM.eigenvalues i - m| ^ (2 * k))

private lemma exists_log_gap {R t : ℝ} (hR : 0 ≤ R) (ht : R < t) :
    ∃ K : ℝ, 0 < K ∧ R * Real.exp (1 / (2 * K)) < t := by
  obtain ⟨r, hr, hrt⟩ := exists_between ht
  have hr0 := hR.trans_lt hr
  have hl := Real.log_pos ((one_lt_div hr0).mpr hrt)
  refine ⟨1 / (2 * Real.log (t / r)), by positivity, ?_⟩
  rw [show 1 / (2 * (1 / (2 * Real.log (t / r)))) = Real.log (t / r) by field_simp,
    Real.exp_log (by have := hR.trans_lt ht; positivity)]
  exact (mul_lt_mul_of_pos_right hr (div_pos (hR.trans_lt ht) hr0)).trans_eq
    (mul_div_cancel₀ _ hr0.ne')

/-- A centered Schatten estimate at every fixed multiple of doubly logarithmic
degree suffices. The degree multiplier may be chosen after the threshold. -/
theorem signSpaceEdgeAt_of_logLog_schatten {m R : ℝ} (hR : 0 ≤ R)
    (hs : ∀ K : ℝ, 0 < K → ∀ r : ℝ, R < r → ∃ N : ℕ,
      ∀ (p : ℕ) [Fact p.Prime], N ≤ p → p % 4 = 1 →
        let k := ⌈K * Real.log (Real.log p)⌉₊
        (((signOp b lam gam eta p - m • 1) ^ (2 * k)).trace / (localSet (ZMod p)).card) ^
          ((↑(2 * k) : ℝ)⁻¹) ≤ r) :
    SignSpaceEdgeAt b lam gam eta (m + R) := by
  apply edge_of_signEV
  intro h hh δ hδ
  obtain ⟨K, hK, hgap⟩ := exists_log_gap hR (show R < h - m by linarith)
  let F := comap (fun p : PrimeIndex => p.val) atTop
  let f (p : PrimeIndex) := K * Real.log (Real.log p.val)
  let v (p : PrimeIndex) := fun i => signEV b lam gam eta p.val p.property.2 i - m
  have hp : Tendsto (fun p : PrimeIndex => p.val) F atTop := tendsto_comap
  have hf : Tendsto f F atTop :=
    ((Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).comp
      (tendsto_natCast_atTop_atTop.comp hp)).const_mul_atTop hK
  have hstrong : IsFStrongConv F v f R := by
    refine ⟨hR, hf.eventually (eventually_ge_atTop _), fun r hr => ?_⟩
    obtain ⟨N, hN⟩ := hs K hK r hr
    filter_upwards [hp.eventually (eventually_ge_atTop N)] with p hn
    unfold v
    rw [signEV_schatten]
    exact hN p.val hn p.property.2
  have ht := eigenvalue_fraction_o_inv_log_of_fStrong hstrong hp hK
    (Eventually.of_forall fun _ => le_rfl) hgap
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_comap.mp (ht.eventually_le_const hδ))
  refine ⟨N, fun p hn => le_trans ?_ (hN p.val hn p rfl)⟩
  rw [Fintype.card_fin]
  refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card ?_)) (Nat.cast_nonneg _)) (Real.log_natCast_nonneg _)
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _, (sub_le_sub (mem_filter.mp hi).2 (le_refl m)).trans
    (le_abs_self _)⟩

open Polynomial in
/-- One-sided shifted-moment dilation transfer (`lem:lift` / `eq:dilationmoment`): if `M • 1 + signOp` is positive semidefinite (equivalently
`-M ≤ (signOp_isHermitian hp).eigenvalues i`) and its normalized `k`-th power trace at
`k = ⌈K log log p⌉₊` satisfies `τ((M • 1 + signOp)^k) ≤ (M + e)^k + C^k / √p` for every `K > 0`
and large `p ≡ 1 (4)`, then `SignSpaceEdgeAt b lam gam eta e`. -/
theorem signSpaceEdgeAt_of_shifted_upper_bound {M e C : ℝ}
    (hMe : 0 < M + e) (hC : 0 < C)
    (hlow : ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (i : localSet (ZMod p)),
      -M ≤ (signOp_isHermitian (b := b) (lam := lam) (gam := gam) (eta := eta) hp).eigenvalues i)
    (hupper : ∀ K : ℝ, 0 < K → ∃ N : ℕ,
      ∀ (p : ℕ) [Fact p.Prime], N ≤ p → p % 4 = 1 →
        let k := ⌈K * Real.log (Real.log p)⌉₊
        ((M • 1 + signOp b lam gam eta p) ^ k).trace / (localSet (ZMod p)).card ≤
          (M + e) ^ k + C ^ k / Real.sqrt p) :
    SignSpaceEdgeAt b lam gam eta e := by
  apply edge_of_signEV
  intro h hh δ hδ
  have hMh : 0 < M + h := by linarith
  have hratio_gt : 1 < (M + h) / (M + e) := (one_lt_div hMe).mpr (by linarith)
  have hlog_pos : 0 < Real.log ((M + h) / (M + e)) := Real.log_pos hratio_gt
  set K : ℝ := 2 / Real.log ((M + h) / (M + e))
  have hK : 0 < K := by positivity
  obtain ⟨N₀, hN₀⟩ := hupper K hK
  have ht1 : Tendsto (fun n : ℕ => (Real.log n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  let α : ℝ := max (K * Real.log (max (C / (M + h)) 1)) 0
  have hα : 0 ≤ α := le_max_right _ _
  have ht2 : Tendsto (fun n : ℕ =>
      Real.log n * (max (C / (M + h)) 1) * (Real.log n) ^ α / Real.sqrt n) atTop (𝓝 0) := by
    have hpow : Tendsto (fun x : ℝ => Real.log x ^ (α + 1) / x ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
      have h1 := isLittleO_log_rpow_rpow_atTop (α + 1) (by norm_num : (0 : ℝ) < 1 / 2)
      exact h1.tendsto_div_nhds_zero
    have hnat : Tendsto (fun n : ℕ =>
        Real.log (n : ℝ) ^ (α + 1) / (n : ℝ) ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
      hpow.comp tendsto_natCast_atTop_atTop
    have hmul := hnat.const_mul (max (C / (M + h)) 1)
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 3] with n hn
    have hlog_pos' : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    rw [Real.rpow_add hlog_pos', Real.rpow_one, Real.sqrt_eq_rpow]
    ring
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (ht1.eventually (Iio_mem_nhds (by linarith : 0 < δ / 2)))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (ht2.eventually (Iio_mem_nhds (by linarith : 0 < δ / 2)))
  obtain ⟨N₃, hN₃⟩ := eventually_atTop.mp
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop 1))
  refine ⟨max (max N₀ N₃) (max N₁ N₂), fun p hp_ge => ?_⟩
  have hpN0 : N₀ ≤ p.val := (le_max_left _ _).trans ((le_max_left _ _).trans hp_ge)
  have hpN3 : N₃ ≤ p.val := (le_max_right _ _).trans ((le_max_left _ _).trans hp_ge)
  have hpN1 : N₁ ≤ p.val := (le_max_left _ _).trans ((le_max_right _ _).trans hp_ge)
  have hpN2 : N₂ ≤ p.val := (le_max_right _ _).trans ((le_max_right _ _).trans hp_ge)
  have : Fact p.val.Prime := ⟨p.property.1⟩
  rcases Nat.eq_zero_or_pos (localSet (ZMod p.val)).card with hcard0 | hcard_pos
  · simp [hcard0, hδ.le]
  have hlogp_gt1 : 1 < Real.log (p.val : ℝ) := hN₃ p.val hpN3
  have hlogp_pos : 0 < Real.log (p.val : ℝ) := by linarith
  have hloglog_pos : 0 < Real.log (Real.log (p.val : ℝ)) := Real.log_pos hlogp_gt1
  set k : ℕ := ⌈K * Real.log (Real.log (p.val : ℝ))⌉₊
  have hcard_posR : (0 : ℝ) < (localSet (ZMod p.val)).card := by exact_mod_cast hcard_pos
  have hM : (signOp b lam gam eta p.val).IsHermitian := signOp_isHermitian p.property.2
  have htrace : ((M • 1 + signOp b lam gam eta p.val) ^ k).trace =
      ∑ i : Fin (localSet (ZMod p.val)).card,
        (M + signEV b lam gam eta p.val p.property.2 i) ^ k := by
    have hpoly : signOp b lam gam eta p.val = Unitary.conjStarAlgAut ℝ _ hM.eigenvectorUnitary
        (diagonalAlgHom ℝ hM.eigenvalues) := by
      simpa using hM.spectral_theorem
    have heq : M • (1 : Matrix _ _ ℝ) + signOp b lam gam eta p.val =
        aeval (signOp b lam gam eta p.val) (Polynomial.C M + X) := by
      simp [Algebra.algebraMap_eq_smul_one]
    rw [heq]
    have htr : ((aeval (signOp b lam gam eta p.val) (Polynomial.C M + X)) ^ k).trace =
        ∑ j : localSet (ZMod p.val), (M + hM.eigenvalues j) ^ k := by
      conv_lhs => rw [hpoly, aeval_algHom_apply, aeval_algHom_apply, ← map_pow,
        Unitary.conjStarAlgAut_apply, trace_mul_cycle]
      simp only [diagonalAlgHom_apply, diagonal_pow, Unitary.coe_star_mul_self, one_mul,
        trace_diagonal]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp
    rw [htr]
    exact (Equiv.sum_comp (Fintype.equivFinOfCardEq
      (Fintype.card_coe (localSet (ZMod p.val)))).symm
      (fun j => (M + hM.eigenvalues j) ^ k)).symm
  have hlow' : ∀ i : Fin (localSet (ZMod p.val)).card,
      -M ≤ signEV b lam gam eta p.val p.property.2 i := fun i =>
    hlow p.val p.property.2 _
  have hmarkov : (#{i : Fin (localSet (ZMod p.val)).card |
        h ≤ signEV b lam gam eta p.val p.property.2 i} : ℝ) / (localSet (ZMod p.val)).card ≤
      ((M + e) / (M + h)) ^ k + (C / (M + h)) ^ k / Real.sqrt (p.val : ℝ) := by
    have hsum_ge : (#{i : Fin (localSet (ZMod p.val)).card |
          h ≤ signEV b lam gam eta p.val p.property.2 i} : ℝ) * (M + h) ^ k ≤
        ∑ i : Fin (localSet (ZMod p.val)).card,
          (M + signEV b lam gam eta p.val p.property.2 i) ^ k := by
      calc _ = ∑ _i ∈ Finset.univ.filter
              (fun i => h ≤ signEV b lam gam eta p.val p.property.2 i), (M + h) ^ k := by
                rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ Finset.univ.filter
              (fun i => h ≤ signEV b lam gam eta p.val p.property.2 i),
              (M + signEV b lam gam eta p.val p.property.2 i) ^ k :=
            Finset.sum_le_sum fun i hi =>
              pow_le_pow_left₀ hMh.le (by linarith [(Finset.mem_filter.mp hi).2]) k
        _ ≤ ∑ i : Fin (localSet (ZMod p.val)).card,
              (M + signEV b lam gam eta p.val p.property.2 i) ^ k :=
            Finset.sum_le_univ_sum_of_nonneg fun i =>
              pow_nonneg (by linarith [hlow' i]) k
    have hub := hN₀ p.val hpN0 p.property.2
    dsimp only at hub
    rw [htrace] at hub
    have hdiv : (#{i : Fin (localSet (ZMod p.val)).card |
          h ≤ signEV b lam gam eta p.val p.property.2 i} : ℝ) / (localSet (ZMod p.val)).card *
          (M + h) ^ k ≤ (M + e) ^ k + C ^ k / Real.sqrt (p.val : ℝ) := by
      calc _ = (#{i | h ≤ signEV b lam gam eta p.val p.property.2 i} : ℝ) * (M + h) ^ k /
              (localSet (ZMod p.val)).card := by ring
        _ ≤ (∑ i, (M + signEV b lam gam eta p.val p.property.2 i) ^ k) /
              (localSet (ZMod p.val)).card :=
            div_le_div_of_nonneg_right hsum_ge hcard_posR.le
        _ ≤ _ := hub
    have hMhk : 0 < (M + h) ^ k := pow_pos hMh k
    rw [div_pow, div_pow, div_div, mul_comm ((M + h) ^ k), ← div_div, ← add_div]
    exact (le_div_iff₀ hMhk).mpr hdiv
  have hb1 : Real.log (p.val : ℝ) * ((M + e) / (M + h)) ^ k ≤ (Real.log (p.val : ℝ))⁻¹ := by
    have hk_ge : K * Real.log (Real.log (p.val : ℝ)) ≤ (k : ℝ) := Nat.le_ceil _
    have hpow_eq : ((M + e) / (M + h)) ^ k =
        Real.exp ((k : ℝ) * -Real.log ((M + h) / (M + e))) := by
      rw [Real.exp_natCast_mul, Real.exp_neg, Real.exp_log (by positivity), inv_div]
    rw [hpow_eq, ← Real.exp_log hlogp_pos, ← Real.exp_add, ← Real.exp_neg]
    apply Real.exp_le_exp.mpr
    have hKmul : K * Real.log ((M + h) / (M + e)) = 2 := by
      dsimp only [K]; field_simp [hlog_pos.ne']
    have hmul := mul_le_mul_of_nonneg_right hk_ge hlog_pos.le
    rw [mul_assoc, mul_comm (Real.log (Real.log (p.val : ℝ))), ← mul_assoc, hKmul] at hmul
    linarith
  have hb2 : Real.log (p.val : ℝ) * ((C / (M + h)) ^ k / Real.sqrt (p.val : ℝ)) ≤
      Real.log (p.val : ℝ) * max (C / (M + h)) 1 * (Real.log (p.val : ℝ)) ^ α /
        Real.sqrt (p.val : ℝ) := by
    have hbase : 1 ≤ max (C / (M + h)) 1 := le_max_right _ _
    have hbase_pos : 0 < max (C / (M + h)) 1 := by linarith
    have hk_le : (k : ℝ) ≤ K * Real.log (Real.log (p.val : ℝ)) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hpow_le : (C / (M + h)) ^ k ≤ max (C / (M + h)) 1 * (Real.log (p.val : ℝ)) ^ α := by
      calc (C / (M + h)) ^ k
          ≤ (max (C / (M + h)) 1) ^ k :=
            pow_le_pow_left₀ (by positivity) (le_max_left _ _) k
        _ = Real.exp ((k : ℝ) * Real.log (max (C / (M + h)) 1)) := by
            rw [Real.exp_natCast_mul, Real.exp_log hbase_pos]
        _ ≤ Real.exp ((K * Real.log (Real.log (p.val : ℝ)) + 1) *
              Real.log (max (C / (M + h)) 1)) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hk_le (Real.log_nonneg hbase))
        _ = max (C / (M + h)) 1 * Real.exp
              ((K * Real.log (max (C / (M + h)) 1)) * Real.log (Real.log (p.val : ℝ))) := by
            rw [add_mul, one_mul, Real.exp_add, Real.exp_log hbase_pos, mul_comm]; ring_nf
        _ ≤ max (C / (M + h)) 1 * (Real.log (p.val : ℝ)) ^ α := by
            rw [Real.rpow_def_of_pos hlogp_pos, mul_comm (Real.log (Real.log (p.val : ℝ)))]
            exact mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) hloglog_pos.le))
              hbase_pos.le
    calc Real.log (p.val : ℝ) * ((C / (M + h)) ^ k / Real.sqrt (p.val : ℝ))
        = Real.log (p.val : ℝ) * (C / (M + h)) ^ k / Real.sqrt (p.val : ℝ) := by ring
      _ ≤ Real.log (p.val : ℝ) * (max (C / (M + h)) 1 * (Real.log (p.val : ℝ)) ^ α) /
            Real.sqrt (p.val : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hlogp_pos.le)
            (Real.sqrt_nonneg _)
      _ = _ := by ring
  have hstep := mul_le_mul_of_nonneg_left hmarkov hlogp_pos.le
  rw [mul_add] at hstep
  have h1 : (Real.log (p.val : ℝ))⁻¹ < δ / 2 := hN₁ p.val hpN1
  have h2 : Real.log (p.val : ℝ) * max (C / (M + h)) 1 * (Real.log (p.val : ℝ)) ^ α /
      Real.sqrt (p.val : ℝ) < δ / 2 := hN₂ p.val hpN2
  linarith

section Table

/-- The forcing threshold may be larger than the upper endpoint of the moment law. -/
theorem SignSpaceMomentApprox.edge_le {z : ℝ} (ha : SignSpaceMomentApprox b lam gam eta l e)
    (hz : e ≤ z) : SignSpaceEdgeAt b lam gam eta z :=
  fun h hh => signSpaceEdgeAt_of_moment_approx ha h (hz.trans_lt hh)

/-- Table 1, row 5 (`thm:quartet`, `0.68634297`). -/
theorem quartet_bound_of_moments (hm : MellinUniformBound)
    (ha : SignSpaceMomentApprox (qParamB : ℝ) 0 0 0 l (35330 / 100000)) :
    paleyCliqueConst < ((68634297 / 100000000 : ℝ) : EReal) := by
  obtain ⟨hle, hlt⟩ := cliqueBound_c68634297_quartet_of_edge_mellin hm
    (signSpaceEdgeAt_of_moment_approx ha)
  exact hle.trans_lt (EReal.coe_lt_coe_iff.mpr hlt)

/-- Table 1, row 6 (`thm:linear`, `0.68030`), up to the certified linear threshold `0.35211`. -/
theorem linear_bound_of_moments_le (hm : MellinUniformBound)
    (ha : SignSpaceMomentApprox (572792982099 / 1000000000000)
      (7389505918 / 1000000000000) 0 0 l e) (he : e ≤ 35211 / 100000) :
    paleyCliqueConst < ((68030 / 100000 : ℝ) : EReal) :=
  cliqueBound_c68030_linear_of_edge_mellin hm (ha.edge_le he)

/-- Table 1, row 7 (`thm:dilation`, `0.66605`), under the stronger direct power-trace hypothesis
on the arithmetic sign compression; for the one-sided shifted-moment dilation bound matching
`lem:lift` (`eq:dilationmoment`), see `dilation_bound_of_shifted_moments`. -/
theorem dilation_bound_of_moments_le (hm : MellinUniformBound)
    (ha : SignSpaceMomentApprox (608788268242 / 1000000000000)
      (18185 / 1000000000000) ((13878429826 / 1000000000000) / (1497 / 1000))
      ((92075206593 / 1000000000000) / (1497 / 1000)) l e)
    (he : e ≤ 393460531394 / 1000000000000) :
    paleyCliqueConst < ((66605 / 100000 : ℝ) : EReal) :=
  cliqueBound_c66605_dilation_of_edge_bounds hm Arithmetic.legendreHasseBound_proved
    (ha.edge_le he)

/-- Table 1, row 7 (`thm:dilation`, `0.66605`), directly from the one-sided shifted-moment
dilation bound of `lem:lift` (`eq:dilationmoment`). -/
theorem dilation_bound_of_shifted_moments (hm : MellinUniformBound)
    {M e C : ℝ} (hMe : 0 < M + e) (hC : 0 < C)
    (he : e ≤ 393460531394 / 1000000000000)
    (hlow : ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (i : localSet (ZMod p)),
      -M ≤ (signOp_isHermitian (b := 608788268242 / 1000000000000)
        (lam := 18185 / 1000000000000)
        (gam := (13878429826 / 1000000000000) / (1497 / 1000))
        (eta := (92075206593 / 1000000000000) / (1497 / 1000)) hp).eigenvalues i)
    (hupper : ∀ K : ℝ, 0 < K → ∃ N : ℕ,
      ∀ (p : ℕ) [Fact p.Prime], N ≤ p → p % 4 = 1 →
        let k := ⌈K * Real.log (Real.log p)⌉₊
        ((M • 1 + signOp (608788268242 / 1000000000000) (18185 / 1000000000000)
          ((13878429826 / 1000000000000) / (1497 / 1000))
          ((92075206593 / 1000000000000) / (1497 / 1000)) p) ^ k).trace /
            (localSet (ZMod p)).card ≤
          (M + e) ^ k + C ^ k / Real.sqrt p) :
    paleyCliqueConst < ((66605 / 100000 : ℝ) : EReal) :=
  cliqueBound_c66605_dilation_of_edge_bounds hm Arithmetic.legendreHasseBound_proved
    (fun h hh => signSpaceEdgeAt_of_shifted_upper_bound hMe hC hlow hupper h (he.trans_lt hh))

/-- Table 1, row 10 (`thm:semi`, `0.64180`), using the undilated witness at the certified
threshold `0.393460531394`. -/
theorem semi_bound_of_moments_le (hm : MellinUniformBound)
    (ha : SignSpaceMomentApprox (608788268242 / 1000000000000)
      (18185 / 1000000000000) (13878429826 / 1000000000000)
      (92075206593 / 1000000000000) l e) (he : e ≤ 393460531394 / 1000000000000) :
    paleyCliqueConst < ((64180 / 100000 : ℝ) : EReal) :=
  cliqueBound_c64180_semicircle_of_edge_bounds hm Arithmetic.legendreHasseBound_proved
    (ha.edge_le he)

end Table

end Paley.Quartet

end
