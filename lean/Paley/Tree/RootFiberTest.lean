/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Tree.BranchTest
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Analysis.Matrix.PosDef

/-!
# The root fiber test on the four-involutions tree

The two stereographic charts and the chord error give the grid guards of Appendix C.2, both for
constant lower bounds and for piecewise-affine interpolated diagonal entries `g^\sharp(t)` on
each stereographic cell (`self_energy_gt_convex_interp_of_grid`,
`bordered_symbol_posDef_of_affine_grid`), together with the bordered Schur inverse comparison
(`bordered_schur_upper_bound`).
Fourier orthogonality transfers the fiber bound to the line, and the last section proves the
abstract finite-support coercivity assembly combining the branch induction of Lemma 10.2 with a
uniform symbol lower bound (wiring a concrete certificate witness to the tree replacement identity
remains separate).
-/

public section

noncomputable section

namespace Paley.Tree

open Matrix Real
open scoped ComplexConjugate

section Charts

/-- The right and left semicircles, traversed with the same sine coordinate. -/
@[expose] def stereoTheta (s : ℤ) (t : ℝ) : ℝ :=
  if s = 1 then 2 * arctan t else π - 2 * arctan t

theorem stereo_coordinates {s : ℤ} (hs : s = 1 ∨ s = -1) (t : ℝ) :
    cos (stereoTheta s t) = s * ((1 - t ^ 2) / (1 + t ^ 2)) ∧
    sin (stereoTheta s t) = 2 * t / (1 + t ^ 2) := by
  have hc : cos (2 * arctan t) = (1 - t ^ 2) / (1 + t ^ 2) := by
    rw [cos_two_mul, cos_sq_arctan]
    field_simp
    ring
  have ht : sin (arctan t) = t * cos (arctan t) := by
    rw [sin_arctan, cos_arctan]; ring
  have hsin : sin (2 * arctan t) = 2 * t / (1 + t ^ 2) := by
    rw [sin_two_mul, ht, show ∀ x : ℝ, 2 * (t * x) * x = 2 * t * x ^ 2 from
      fun x => by ring, cos_sq_arctan]
    ring
  rcases hs with rfl | rfl <;> norm_num [stereoTheta, cos_pi_sub, sin_pi_sub, hc, hsin]

/-- Negative parameters cover the lower half without any reality hypothesis. -/
theorem stereo_covers_circle (θ : ℝ) :
    ∃ (s : ℤ) (t : ℝ), (s = 1 ∨ s = -1) ∧ t ∈ Set.Icc (-1 : ℝ) 1 ∧
      cos (stereoTheta s t) = cos θ ∧ sin (stereoTheta s t) = sin θ := by
  let x := |cos θ|
  have hx : 0 ≤ x := abs_nonneg _
  have h : sin θ ^ 2 + x ^ 2 = 1 := by simp [x, sin_sq_add_cos_sq]
  let t := sin θ / (1 + x)
  have ht : t ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [Set.mem_Icc, ← abs_le, abs_div, abs_of_pos (by positivity : 0 < 1 + x)]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith [abs_sin_le_one θ])
  have he : 1 + t ^ 2 = 2 / (1 + x) := by
    dsimp [t]
    field_simp
    nlinarith
  have hc : (1 - t ^ 2) / (1 + t ^ 2) = x := by
    apply (div_eq_iff (by positivity)).mpr
    rw [show 1 - t ^ 2 = 2 - (1 + t ^ 2) by ring, he]
    field_simp
    ring
  have hy : 2 * t / (1 + t ^ 2) = sin θ := by
    rw [he]
    dsimp [t]
    field_simp
  obtain ⟨s, hs, hsign⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ s * x = cos θ := by
    rcases le_total 0 (cos θ) with hθ | hθ
    · exact ⟨1, Or.inl rfl, by simp [x, abs_of_nonneg hθ]⟩
    · exact ⟨-1, Or.inr rfl, by simp [x, abs_of_nonpos hθ]⟩
  exact ⟨s, t, hs, ht, by rw [(stereo_coordinates hs t).1, hc, hsign],
    by rw [(stereo_coordinates hs t).2, hy]⟩

/-- Signed angular speed on a chart. -/
@[expose] def stereoSpeed (s : ℤ) (t : ℝ) : ℝ := s * (2 / (1 + t ^ 2))

/-- Signed angular acceleration on a chart. -/
@[expose] def stereoAccel (s : ℤ) (t : ℝ) : ℝ := s * (-4 * t / (1 + t ^ 2) ^ 2)

variable {s : ℤ}

theorem hasDerivAt_stereoTheta (hs : s = 1 ∨ s = -1) (t : ℝ) :
    HasDerivAt (stereoTheta s) (stereoSpeed s t) t := by
  have hd := (hasDerivAt_arctan t).const_mul 2
  rcases hs with rfl | rfl
  · unfold stereoTheta; simpa [stereoSpeed, div_eq_mul_inv] using hd
  · unfold stereoTheta; simpa [stereoSpeed, div_eq_mul_inv] using hd.const_sub π

theorem hasDerivAt_stereoSpeed (s : ℤ) (t : ℝ) :
    HasDerivAt (stereoSpeed s) (stereoAccel s t) t := by
  have hd := ((hasDerivAt_const t (2 : ℝ)).div
    (((hasDerivAt_id' t).pow 2).const_add 1) (by change 1 + t ^ 2 ≠ 0; positivity)).const_mul
      (s : ℝ)
  convert hd using 1
  · rfl
  simp only [stereoAccel, Pi.pow_apply]
  push_cast
  ring

theorem stereo_deriv_bounds (hs : s = 1 ∨ s = -1) (t : ℝ) :
    |stereoSpeed s t| ≤ 2 ∧ |stereoAccel s t| ≤ 2 := by
  have hu : |(s : ℝ)| = 1 := by rcases hs with rfl | rfl <;> norm_num
  unfold stereoSpeed stereoAccel
  rw [abs_mul, abs_mul (s : ℝ), hu, one_mul, one_mul, abs_of_pos (by positivity),
    abs_div, abs_mul, abs_of_pos (by positivity : 0 < (1 + t ^ 2) ^ 2)]
  constructor
  · rw [div_le_iff₀ (by positivity)]
    nlinarith
  · rw [div_le_iff₀ (by positivity), abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    nlinarith [sq_nonneg (|t| - 1), sq_abs t, sq_nonneg (t ^ 2)]

/-- A single integer harmonic of the fiber. -/
@[expose] def phase (k : ℤ) (θ : ℝ) : ℂ := Complex.exp (↑((k : ℝ) * θ) * Complex.I)

/-- Curvature allowance for one harmonic, including negative frequencies. -/
@[expose] def phaseCurvature (k : ℤ) : ℝ := 4 * (k : ℝ) ^ 2 + 2 * |(k : ℝ)|

theorem phaseCurvature_double (k : ℤ) :
    phaseCurvature (2 * k) = 16 * (k : ℝ) ^ 2 + 4 * |(k : ℝ)| := by
  norm_num [phaseCurvature, abs_mul]
  ring

theorem phase_eq_exp (k : ℤ) (θ : ℝ) :
    phase k θ = Complex.exp (k * (θ * Complex.I)) := by
  simp [phase, mul_assoc]

private lemma phase_congr {θ ψ : ℝ} (hc : cos θ = cos ψ) (hs : sin θ = sin ψ) (k : ℤ) :
    phase k θ = phase k ψ := by
  rw [phase_eq_exp, phase_eq_exp, Complex.exp_intCast_mul, Complex.exp_intCast_mul]
  congr 1
  exact Complex.ext (by simpa using hc) (by simpa using hs)

private def phaseFactor (k s : ℤ) (t : ℝ) : ℂ :=
  ↑((k : ℝ) * stereoSpeed s t) * Complex.I

private def phaseD (k s : ℤ) (t : ℝ) : ℂ :=
  phase k (stereoTheta s t) * phaseFactor k s t

private def phaseDD (k s : ℤ) (t : ℝ) : ℂ :=
  phaseD k s t * phaseFactor k s t +
    phase k (stereoTheta s t) * (↑((k : ℝ) * stereoAccel s t) * Complex.I)

private lemma phase_deriv (hs : s = 1 ∨ s = -1) (k : ℤ) (t : ℝ) :
    HasDerivAt (fun x => phase k (stereoTheta s x)) (phaseD k s t) t :=
  (((hasDerivAt_stereoTheta hs t).const_mul (k : ℝ)).ofReal_comp.mul_const Complex.I).cexp

private lemma phase_deriv₂ (hs : s = 1 ∨ s = -1) (k : ℤ) (t : ℝ) :
    HasDerivAt (phaseD k s) (phaseDD k s t) t :=
  (phase_deriv hs k t).mul
    (((hasDerivAt_stereoSpeed s t).const_mul (k : ℝ)).ofReal_comp.mul_const Complex.I)

private lemma phaseDD_bound (hs : s = 1 ∨ s = -1) (k : ℤ) (t : ℝ) :
    ‖phaseDD k s t‖ ≤ phaseCurvature k := by
  obtain ⟨hv, ha⟩ := stereo_deriv_bounds hs t
  unfold phaseDD
  refine (norm_add_le _ _).trans ?_
  simp only [phaseD, phaseFactor, phase, norm_mul, Complex.norm_exp_ofReal_mul_I,
    Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, one_mul, mul_one]
  calc
    _ ≤ |(k : ℝ)| * 2 * (|(k : ℝ)| * 2) + |(k : ℝ)| * 2 := by gcongr
    _ = phaseCurvature k := by
      unfold phaseCurvature
      nlinarith [sq_abs (k : ℝ)]

/-- Complex estimate before taking either coordinate. -/
theorem phase_curvature_bound (hs : s = 1 ∨ s = -1) (k : ℤ) (t : ℝ) :
    ‖deriv (deriv (fun x => phase k (stereoTheta s x))) t‖ ≤ phaseCurvature k := by
  rw [show deriv (fun x => phase k (stereoTheta s x)) = phaseD k s from
    funext fun x => (phase_deriv hs k x).deriv, (phase_deriv₂ hs k t).deriv]
  exact phaseDD_bound hs k t

private lemma cos_projection (hs : s = 1 ∨ s = -1) (k : ℤ) (t : ℝ) :
    deriv (deriv (fun x => cos (k * stereoTheta s x))) t = (phaseDD k s t).re := by
  have hd : deriv (fun x => cos (k * stereoTheta s x)) = Complex.reCLM ∘ phaseD k s := by
    funext x
    simp only [Function.comp_def, Complex.reCLM_apply]
    simpa only [Function.comp_def, Complex.reCLM_apply, phase,
      Complex.exp_ofReal_mul_I_re] using
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (phase_deriv hs k x)).deriv
  rw [hd, (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (phase_deriv₂ hs k t)).deriv]
  rfl

theorem cos_stereo_second_deriv (hs : s = 1 ∨ s = -1) (k : ℤ) (t : ℝ) :
    deriv (deriv (fun x => cos (k * stereoTheta s x))) t =
      - (k : ℝ) ^ 2 * stereoSpeed s t ^ 2 * cos (k * stereoTheta s t) -
      k * stereoAccel s t * sin (k * stereoTheta s t) := by
  rw [cos_projection hs]
  simp only [phaseDD, phaseD, phaseFactor, Complex.add_re, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  unfold phase
  rw [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  ring

theorem cos_curvature_bound (hs : s = 1 ∨ s = -1) (k : ℤ) (t : ℝ) :
    |deriv (deriv (fun x => cos (k * stereoTheta s x))) t| ≤
      4 * (k : ℝ) ^ 2 + 2 * |(k : ℝ)| := by
  rw [cos_projection hs]
  exact (Complex.abs_re_le_norm _).trans (phaseDD_bound hs k t)

private lemma sin_projection (hs : s = 1 ∨ s = -1) (k : ℤ) (t : ℝ) :
    deriv (deriv (fun x => sin (k * stereoTheta s x))) t = (phaseDD k s t).im := by
  have hd : deriv (fun x => sin (k * stereoTheta s x)) = Complex.imCLM ∘ phaseD k s := by
    funext x
    simp only [Function.comp_def, Complex.imCLM_apply]
    simpa only [Function.comp_def, Complex.imCLM_apply, phase,
      Complex.exp_ofReal_mul_I_im] using
      (Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (phase_deriv hs k x)).deriv
  rw [hd, (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (phase_deriv₂ hs k t)).deriv]
  rfl

theorem sin_stereo_second_deriv (hs : s = 1 ∨ s = -1) (k : ℤ) (t : ℝ) :
    deriv (deriv (fun x => sin (k * stereoTheta s x))) t =
      - (k : ℝ) ^ 2 * stereoSpeed s t ^ 2 * sin (k * stereoTheta s t) +
      k * stereoAccel s t * cos (k * stereoTheta s t) := by
  rw [sin_projection hs]
  simp only [phaseDD, phaseD, phaseFactor, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  unfold phase
  rw [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  ring

theorem sin_curvature_bound (hs : s = 1 ∨ s = -1) (k : ℤ) (t : ℝ) :
    |deriv (deriv (fun x => sin (k * stereoTheta s x))) t| ≤
      4 * (k : ℝ) ^ 2 + 2 * |(k : ℝ)| := by
  rw [sin_projection hs]
  exact (Complex.abs_im_le_norm _).trans (phaseDD_bound hs k t)

end Charts

section Grid

/-- Exact cellwise chord lower bound: if `f x - (M / 2) x²` is concave on `[a, b]`,
then `f t` stays above the affine chord joining `(a, f a)` to `(b, f b)` minus `M (b - a)² / 8`. -/
theorem concave_affine_chord_lower_bound {f : ℝ → ℝ} {a b M : ℝ} (hab : a < b) (hM : 0 ≤ M)
    (hf : ConcaveOn ℝ (Set.Icc a b) (fun x => f x - M / 2 * x ^ 2))
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    ((b - t) / (b - a)) * f a + ((t - a) / (b - a)) * f b - M * (b - a) ^ 2 / 8 ≤ f t := by
  have hp := sub_pos.mpr hab
  let u := (b - t) / (b - a)
  let v := (t - a) / (b - a)
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr ht.2) hp.le
  have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr ht.1) hp.le
  have he : u + v = 1 := by unfold u v; field_simp; ring
  have hx : u * a + v * b = t := by unfold u v; field_simp; ring
  have hc := hf.2 (Set.left_mem_Icc.mpr hab.le) (Set.right_mem_Icc.mpr hab.le) hu hv he
  simp only [smul_eq_mul, hx] at hc
  have hq : u * (M / 2 * a ^ 2) + v * (M / 2 * b ^ 2) =
      M / 2 * t ^ 2 + M / 2 * (t - a) * (b - t) := by
    unfold u v
    field_simp
    ring
  linarith only [hc, hq, mul_nonneg hM (sq_nonneg (2 * t - a - b))]

/-- The upper curvature bound makes the function minus the quadratic concave.
The opposite curvature inequality would only control excursions above the chord. -/
theorem convex_endpoint_lower_bound {f : ℝ → ℝ} {a b M : ℝ} (hab : a < b) (hM : 0 ≤ M)
    (hf : ConcaveOn ℝ (Set.Icc a b) (fun x => f x - M / 2 * x ^ 2))
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    min (f a) (f b) - M * (b - a) ^ 2 / 8 ≤ f t := by
  have hp := sub_pos.mpr hab
  let u := (b - t) / (b - a)
  let v := (t - a) / (b - a)
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr ht.2) hp.le
  have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr ht.1) hp.le
  have he : u + v = 1 := by unfold u v; field_simp; ring
  have hm := add_le_add (mul_le_mul_of_nonneg_left (min_le_left (f a) (f b)) hu)
    (mul_le_mul_of_nonneg_left (min_le_right (f a) (f b)) hv)
  rw [← add_mul, he, one_mul] at hm
  exact le_trans (by linarith only [hm]) (concave_affine_chord_lower_bound hab hM hf ht)

/-- Second-derivative form of the exact cellwise affine chord lower bound. -/
theorem affine_chord_of_second_deriv {f : ℝ → ℝ} {a b M : ℝ} (hab : a < b) (hM : 0 ≤ M)
    (hc : ContinuousOn f (Set.Icc a b))
    (hd : ∀ t ∈ Set.Ioo a b, DifferentiableAt ℝ f t)
    (hdd : ∀ t ∈ Set.Ioo a b, DifferentiableAt ℝ (deriv f) t)
    (hb : ∀ t ∈ Set.Ioo a b, deriv (deriv f) t ≤ M)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    ((b - t) / (b - a)) * f a + ((t - a) / (b - a)) * f b - M * (b - a) ^ 2 / 8 ≤ f t := by
  refine concave_affine_chord_lower_bound hab hM ?_ ht
  apply concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc a b)
    (f' := fun x => deriv f x - M * x) (f'' := fun x => deriv (deriv f) x - M)
  · exact hc.sub (by fun_prop)
  · rw [interior_Icc]
    intro x hx
    have hq : HasDerivAt (fun y => M / 2 * y ^ 2) (M * x) x := by
      convert ((hasDerivAt_id' x).pow 2).const_mul (M / 2) using 1
      norm_num
      ring
    exact ((hd x hx).hasDerivAt.sub hq).hasDerivWithinAt
  · rw [interior_Icc]
    intro x hx
    have hq : HasDerivAt (fun y => M * y) M x := by
      simpa using (hasDerivAt_id' x).const_mul M
    exact ((hdd x hx).hasDerivAt.sub hq).hasDerivWithinAt
  · rw [interior_Icc]
    exact fun x hx => sub_nonpos.mpr (hb x hx)

theorem lower_of_second_deriv {f : ℝ → ℝ} {a b M : ℝ} (hab : a < b) (hM : 0 ≤ M)
    (hc : ContinuousOn f (Set.Icc a b))
    (hd : ∀ t ∈ Set.Ioo a b, DifferentiableAt ℝ f t)
    (hdd : ∀ t ∈ Set.Ioo a b, DifferentiableAt ℝ (deriv f) t)
    (hb : ∀ t ∈ Set.Ioo a b, deriv (deriv f) t ≤ M)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    min (f a) (f b) - M * (b - a) ^ 2 / 8 ≤ f t := by
  have hp := sub_pos.mpr hab
  have hu : 0 ≤ (b - t) / (b - a) := div_nonneg (sub_nonneg.mpr ht.2) hp.le
  have hv : 0 ≤ (t - a) / (b - a) := div_nonneg (sub_nonneg.mpr ht.1) hp.le
  have he : (b - t) / (b - a) + (t - a) / (b - a) = 1 := by field_simp; ring
  have hm := add_le_add (mul_le_mul_of_nonneg_left (min_le_left (f a) (f b)) hu)
    (mul_le_mul_of_nonneg_left (min_le_right (f a) (f b)) hv)
  rw [← add_mul, he, one_mul] at hm
  exact le_trans (by linarith only [hm])
    (affine_chord_of_second_deriv hab hM hc hd hdd hb ht)

/-- Piecewise-affine interpolation on the uniform `N`-cell grid of `[0, 1]`. -/
@[expose] def gridInterp (N : ℕ) (vals : ℕ → ℝ) (t : ℝ) : ℝ :=
  if 1 ≤ t then vals N
  else
    let i := ⌊t * N⌋₊
    let u := (i + 1 : ℝ) - t * N
    let v := t * N - (i : ℝ)
    u * vals i + v * vals (i + 1)

/-- On `[0, 1]`, if `f` has `|f''| ≤ M` and satisfies `L (i / N) ≤ f (i / N) - M / (8 N²)` at every
grid endpoint `i ≤ N` for a convex function `R` applied to `vals`, then `R (gridInterp N vals t)`
stays below `f t` on the entire interval `[0, 1]`. -/
theorem convex_gridInterp_le_of_curvature {f R : ℝ → ℝ} {I : Set ℝ} {N : ℕ} (hN : 0 < N)
    {M δ : ℝ} (hM : 0 ≤ M) (hR : ConvexOn ℝ I R)
    {vals : ℕ → ℝ} (hvals : ∀ i ≤ N, vals i ∈ I)
    (hc : ContinuousOn f (Set.Icc 0 1))
    (hd : ∀ t ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ f t)
    (hdd : ∀ t ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ (deriv f) t)
    (hb : ∀ t ∈ Set.Ioo (0 : ℝ) 1, |deriv (deriv f) t| ≤ M)
    (grid : ∀ i : ℕ, i ≤ N → R (vals i) + δ ≤ f (i / (N : ℝ)) - M / (8 * N ^ 2))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    R (gridInterp N vals t) + δ ≤ f t := by
  have hp : (0 : ℝ) < N := by exact_mod_cast hN
  rcases ht.2.eq_or_lt with rfl | hlt
  · simp only [gridInterp, le_rfl, ↓reduceIte]
    have h := grid N le_rfl
    rw [div_self hp.ne'] at h
    exact h.trans (sub_le_self _ (by positivity))
  simp only [gridInterp, not_le.mpr hlt, ↓reduceIte]
  let i := ⌊t * N⌋₊
  have htn := mul_nonneg ht.1 hp.le
  have hi : i < N := (Nat.floor_lt htn).mpr (by nlinarith)
  let a := (i : ℝ) / (N : ℝ)
  let b := ((i + 1 : ℕ) : ℝ) / (N : ℝ)
  have ha : 0 ≤ a := by unfold a; positivity
  have h1 : b ≤ 1 := (div_le_one hp).mpr (by exact_mod_cast hi)
  have hab : a < b := by unfold a b; gcongr; omega
  have hsub := Set.Ioo_subset_Ioo ha h1
  have hmem : t ∈ Set.Icc a b :=
    ⟨(div_le_iff₀ hp).mpr (Nat.floor_le htn), (le_div_iff₀ hp).mpr
      (by simpa [i] using (Nat.lt_floor_add_one (t * N)).le)⟩
  have hu_eq : (b - t) / (b - a) = (i + 1 : ℝ) - t * N := by
    unfold a b; push_cast; field_simp; ring
  have hv_eq : (t - a) / (b - a) = t * N - (i : ℝ) := by
    unfold a b; push_cast; field_simp; ring
  have hu : 0 ≤ (i + 1 : ℝ) - t * N := by
    rw [← hu_eq]; exact div_nonneg (sub_nonneg.mpr hmem.2) (sub_pos.mpr hab).le
  have hv : 0 ≤ t * N - (i : ℝ) := by
    rw [← hv_eq]; exact div_nonneg (sub_nonneg.mpr hmem.1) (sub_pos.mpr hab).le
  have huv : ((i + 1 : ℝ) - t * N) + (t * N - (i : ℝ)) = 1 := by ring
  have hconv := hR.2 (hvals i hi.le) (hvals (i + 1) hi) hu hv huv
  simp only [smul_eq_mul] at hconv
  have hchord := affine_chord_of_second_deriv hab hM (hc.mono (Set.Icc_subset_Icc ha h1))
    (fun x hx => hd x (hsub hx)) (fun x hx => hdd x (hsub hx))
    (fun x hx => (abs_le.mp (hb x (hsub hx))).2) hmem
  have he : M * (b - a) ^ 2 / 8 = M / (8 * N ^ 2) := by
    unfold a b; push_cast; field_simp; ring
  rw [hu_eq, hv_eq, he] at hchord
  have hgi := grid i hi.le
  have hgi1 := grid (i + 1) hi
  have hcomb : ((i + 1 : ℝ) - t * N) * (R (vals i) + δ) +
      (t * N - (i : ℝ)) * (R (vals (i + 1)) + δ) ≤
      ((i + 1 : ℝ) - t * N) * (f a - M / (8 * N ^ 2)) +
      (t * N - (i : ℝ)) * (f b - M / (8 * N ^ 2)) :=
    add_le_add (mul_le_mul_of_nonneg_left hgi hu) (mul_le_mul_of_nonneg_left hgi1 hv)
  have hδ : ((i + 1 : ℝ) - t * N) * (R (vals i) + δ) +
      (t * N - (i : ℝ)) * (R (vals (i + 1)) + δ) =
      ((i + 1 : ℝ) - t * N) * R (vals i) + (t * N - (i : ℝ)) * R (vals (i + 1)) + δ := by
    linear_combination δ * huv
  have hM' : ((i + 1 : ℝ) - t * N) * (f a - M / (8 * N ^ 2)) +
      (t * N - (i : ℝ)) * (f b - M / (8 * N ^ 2)) =
      ((i + 1 : ℝ) - t * N) * f a + (t * N - (i : ℝ)) * f b - M / (8 * N ^ 2) := by
    linear_combination -(M / (8 * N ^ 2)) * huv
  linarith only [hconv, hcomb, hδ, hM', hchord]

/-- Check all N+1 endpoints of the equal mesh on [0,1]. -/
theorem real_lower_of_grid_curvature {f : ℝ → ℝ} {N : ℕ} (hN : 0 < N) {M c : ℝ}
    (hM : 0 ≤ M) (hc : ContinuousOn f (Set.Icc 0 1))
    (hd : ∀ t ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ f t)
    (hdd : ∀ t ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ (deriv f) t)
    (hb : ∀ t ∈ Set.Ioo (0 : ℝ) 1, |deriv (deriv f) t| ≤ M)
    (grid : ∀ i : ℕ, i ≤ N → c ≤ f (i / (N : ℝ)) - M / (8 * N ^ 2))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : c ≤ f t := by
  have hp : (0 : ℝ) < N := by exact_mod_cast hN
  rcases ht.2.eq_or_lt with he | hlt
  · subst t
    have h := grid N le_rfl
    rw [div_self hp.ne'] at h
    exact h.trans (sub_le_self _ (by positivity))
  let i := ⌊t * N⌋₊
  have htn := mul_nonneg ht.1 hp.le
  have hi : i < N := (Nat.floor_lt htn).mpr (by nlinarith)
  let a := i / (N : ℝ)
  let b := (i + 1 : ℕ) / (N : ℝ)
  have ha : 0 ≤ a := by unfold a; positivity
  have h1 : b ≤ 1 := (div_le_one hp).mpr (by exact_mod_cast hi)
  have hab : a < b := by unfold a b; gcongr; omega
  have hsub := Set.Ioo_subset_Ioo ha h1
  have hmem : t ∈ Set.Icc a b :=
    ⟨(div_le_iff₀ hp).mpr (Nat.floor_le htn), (le_div_iff₀ hp).mpr
      (by simpa [i] using (Nat.lt_floor_add_one (t * N)).le)⟩
  refine le_trans ?_ (lower_of_second_deriv hab hM (hc.mono (Set.Icc_subset_Icc ha h1))
    (fun x hx => hd x (hsub hx)) (fun x hx => hdd x (hsub hx))
    (fun x hx => (abs_le.mp (hb x (hsub hx))).2) hmem)
  have he : M * (b - a) ^ 2 / 8 = M / (8 * N ^ 2) := by
    unfold b a
    push_cast
    field_simp
    ring
  rw [he, le_sub_iff_add_le, le_min_iff]
  exact ⟨le_sub_iff_add_le.mp (grid i hi.le), le_sub_iff_add_le.mp (grid (i + 1) hi)⟩

end Grid

section Harmonics

variable {ι : Type*} (A : Finset ι) (k : ι → ℤ) (z : ι → ℂ)

/-- A real trigonometric polynomial written with complex coefficients. -/
@[expose] def harmonicSum (θ : ℝ) : ℝ := ∑ i ∈ A, (phase (k i) θ * z i).re

private lemma harmonic_derivatives {s : ℤ} (hs : s = 1 ∨ s = -1) :
    let f := fun t => harmonicSum A k z (stereoTheta s t)
    Differentiable ℝ f ∧ Differentiable ℝ (deriv f) ∧
    ∀ t, |deriv (deriv f) t| ≤ ∑ i ∈ A, ‖z i‖ * phaseCurvature (k i) := by
  let f := fun t => harmonicSum A k z (stereoTheta s t)
  let g := fun t => ∑ i ∈ A, (phaseD (k i) s t * z i).re
  let h := fun t => ∑ i ∈ A, (phaseDD (k i) s t * z i).re
  have hd (t : ℝ) : HasDerivAt f (g t) t := by
    apply HasDerivAt.fun_sum (A := fun i x => (phase (k i) (stereoTheta s x) * z i).re)
    intro i _
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t ((phase_deriv hs (k i) t).mul_const _)
  have he (t : ℝ) : HasDerivAt g (h t) t := by
    apply HasDerivAt.fun_sum (A := fun i x => (phaseD (k i) s x * z i).re)
    intro i _
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t ((phase_deriv₂ hs (k i) t).mul_const _)
  refine ⟨fun t => (hd t).differentiableAt, ?_⟩
  change Differentiable ℝ (deriv f) ∧ ∀ t, |deriv (deriv f) t| ≤ _
  rw [show deriv f = g from funext fun t => (hd t).deriv]
  refine ⟨fun t => (he t).differentiableAt, fun t => ?_⟩
  rw [(he t).deriv]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (phaseDD_bound hs _ _) (norm_nonneg _)

private lemma phase_neg (k : ℤ) (θ : ℝ) : phase k (-θ) = conj (phase k θ) := by
  simp [phase, ← Complex.exp_conj]

private lemma harmonic_reflect (θ : ℝ) :
    harmonicSum A k z (-θ) = harmonicSum A k (fun i => conj (z i)) θ := by
  apply Finset.sum_congr rfl
  intro i _
  rw [phase_neg, ← Complex.conj_re (phase _ _ * conj _), map_mul, Complex.conj_conj]

private lemma harmonic_grid {N : ℕ} (hN : 0 < N) {M c : ℝ} (hM : 0 ≤ M)
    (hb : ∑ i ∈ A, ‖z i‖ * phaseCurvature (k i) ≤ M)
    (grid : ∀ (s : ℤ), s = 1 ∨ s = -1 → ∀ i : ℕ, i ≤ N →
      let θ := stereoTheta s (i / (N : ℝ))
      c ≤ harmonicSum A k z θ - M / (8 * N ^ 2) ∧
      c ≤ harmonicSum A k z (-θ) - M / (8 * N ^ 2)) (θ : ℝ) :
    c ≤ harmonicSum A k z θ := by
  obtain ⟨s, t, hs, ht, hcos, hsin⟩ := stereo_covers_circle θ
  have he : harmonicSum A k z (stereoTheta s t) = harmonicSum A k z θ := by
    apply Finset.sum_congr rfl
    intro i _
    rw [phase_congr hcos hsin]
  rw [← he]
  rcases le_total 0 t with hp | hn
  · obtain ⟨hd, hdd, h⟩ := harmonic_derivatives A k z hs
    exact real_lower_of_grid_curvature hN hM hd.continuous.continuousOn
      (fun x _ => hd x) (fun x _ => hdd x) (fun x _ => (h x).trans hb)
      (fun i hi => (grid s hs i hi).1) ⟨hp, ht.2⟩
  · have er : harmonicSum A k z (stereoTheta s t) =
        harmonicSum A k z (-(stereoTheta s (-t))) := by
      apply Finset.sum_congr rfl
      intro i _
      have hc : cos (stereoTheta s t) = cos (-stereoTheta s (-t)) := by
        simp [(stereo_coordinates hs _).1]
      have hy : sin (stereoTheta s t) = sin (-stereoTheta s (-t)) := by
        simp [(stereo_coordinates hs _).2, neg_div]
      rw [phase_congr hc hy]
    rw [er, harmonic_reflect]
    obtain ⟨hd, hdd, h⟩ := harmonic_derivatives A k (fun i => conj (z i)) hs
    apply real_lower_of_grid_curvature hN hM hd.continuous.continuousOn
      (fun x _ => hd x) (fun x _ => hdd x) _ _ ⟨neg_nonneg.mpr hn, by linarith [ht.1]⟩
    · intro x _
      simpa using (h x).trans (by simpa using hb : _ ≤ M)
    · intro i hi
      rw [← harmonic_reflect]
      exact (grid s hs i hi).2

/-- The cosine polynomial for the self-energy needs only the upper semicircle. -/
theorem self_energy_lower_of_grid {N m : ℕ} (hN : 0 < N) (d : ℕ → ℝ) {c : ℝ}
    (grid : ∀ s : ℤ, s = 1 ∨ s = -1 → ∀ i : ℕ, i ≤ N →
      c ≤ (∑ j ∈ Finset.range (m + 1), d j * cos (j * stereoTheta s (i / (N : ℝ)))) -
        (∑ j ∈ Finset.range (m + 1), |d j| * (4 * (j : ℝ) ^ 2 + 2 * j)) / (8 * N ^ 2))
    (θ : ℝ) : c ≤ ∑ j ∈ Finset.range (m + 1), d j * cos (j * θ) := by
  let B := Finset.range (m + 1)
  have he (x : ℝ) : harmonicSum B (fun j => j) (fun j => d j) x =
      ∑ j ∈ B, d j * cos (j * x) := by
    apply Finset.sum_congr rfl
    intro j _
    rw [Complex.mul_re, phase, Complex.exp_ofReal_mul_I_re]
    simp [mul_comm]
  rw [← he]
  apply harmonic_grid B (fun j => j) (fun j => d j) hN
    (M := ∑ j ∈ B, |d j| * (4 * (j : ℝ) ^ 2 + 2 * j)) (by positivity)
  · simp [phaseCurvature]
  · intro s hs i hi
    dsimp only
    rw [he, he]
    simpa [B] using And.intro (grid s hs i hi) (grid s hs i hi)

/-- Pointwise comparison `R (g^\sharp(t)) + δ ≤ d(θ(t))` on `[0, 1]` for a convex `R`-transform
and piecewise-affine stereographic upper bound `g^\sharp = gridInterp N (gVals s)`
(Appendix C.2). -/
theorem self_energy_gt_convex_interp_of_grid {N m : ℕ} (hN : 0 < N) (d : ℕ → ℝ)
    {R : ℝ → ℝ} {I : Set ℝ} (hR : ConvexOn ℝ I R)
    {gVals : ℤ → ℕ → ℝ} {δ : ℝ} {s : ℤ} (hs : s = 1 ∨ s = -1)
    (hg : ∀ i ≤ N, gVals s i ∈ I)
    (grid : ∀ i : ℕ, i ≤ N →
      R (gVals s i) + δ ≤
        (∑ j ∈ Finset.range (m + 1), d j * cos (j * stereoTheta s (i / (N : ℝ)))) -
          (∑ j ∈ Finset.range (m + 1), |d j| * (4 * (j : ℝ) ^ 2 + 2 * j)) / (8 * N ^ 2))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    R (gridInterp N (gVals s) t) + δ ≤
      ∑ j ∈ Finset.range (m + 1), d j * cos (j * stereoTheta s t) := by
  let B := Finset.range (m + 1)
  have he (x : ℝ) : harmonicSum B (fun j => j) (fun j => d j) x =
      ∑ j ∈ B, d j * cos (j * x) := by
    apply Finset.sum_congr rfl
    intro j _
    rw [Complex.mul_re, phase, Complex.exp_ofReal_mul_I_re]
    simp [mul_comm]
  rw [← he]
  obtain ⟨hd, hdd, hb⟩ := harmonic_derivatives B (fun j => j) (fun j => d j) hs
  have hM : 0 ≤ ∑ j ∈ B, |d j| * (4 * (j : ℝ) ^ 2 + 2 * j) := by positivity
  refine convex_gridInterp_le_of_curvature hN hM hR hg hd.continuous.continuousOn
    (fun x _ => hd x) (fun x _ => hdd x) (fun x _ => ?_) (fun i hi => ?_) ht
  · refine (hb x).trans_eq ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [phaseCurvature]
  · rw [he]
    exact grid i hi

end Harmonics

section Fibers

variable {n : ℕ}

/-- Translation frequencies of a banded kernel. -/
@[expose] def band (S : ℕ) := Finset.Icc (-(S : ℤ)) (S : ℤ)

/-- Fourier symbol, with positive exponent for the displacement x - y. -/
@[expose] def symbol (S : ℕ) (K : ℤ → Matrix (Fin n) (Fin n) ℂ) (θ : ℝ) :
    Matrix (Fin n) (Fin n) ℂ := ∑ k ∈ band S, phase k θ • K k

/-- Squared Euclidean norm of a cell. -/
@[expose] def cellNormSq (v : Fin n → ℂ) : ℝ := ∑ i, ‖v i‖ ^ 2

/-- Row sum of bounds for the second derivative, grouping entries of equal frequency. -/
@[expose] def curvatureRow (S : ℕ) (K : ℤ → Matrix (Fin n) (Fin n) ℂ) (i : Fin n) : ℝ :=
  ∑ k ∈ band S, (∑ j, ‖K k i j‖) * phaseCurvature k

private lemma band_sum_neg (S : ℕ) {R : Type*} [AddCommMonoid R] (f : ℤ → R) :
    ∑ k ∈ band S, f (-k) = ∑ k ∈ band S, f k := by
  refine Finset.sum_bij' (fun k _ => -k) (fun k _ => -k) ?_ ?_ ?_ ?_ ?_
  · intro k hk; simp only [band, Finset.mem_Icc] at hk ⊢; omega
  · intro k hk; simp only [band, Finset.mem_Icc] at hk ⊢; omega
  · intro k _; simp
  · intro k _; simp
  · intro k _; simp

private lemma quad_row (L : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) :
    2 * ‖star v ⬝ᵥ (L *ᵥ v)‖ ≤
      (∑ i, (∑ j, ‖L i j‖) * ‖v i‖ ^ 2) + ∑ i, (∑ j, ‖Lᴴ i j‖) * ‖v i‖ ^ 2 := by
  simp only [mulVec, dotProduct, Pi.star_apply, Finset.sum_mul, Finset.mul_sum,
    conjTranspose_apply, norm_star]
  rw [Finset.sum_comm (f := fun i j => ‖L j i‖ * ‖v i‖ ^ 2), ← Finset.sum_add_distrib]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [norm_mul, norm_star]
  nlinarith only [mul_nonneg (norm_nonneg (L i j)) (sq_nonneg (‖v i‖ - ‖v j‖))]

variable {S : ℕ} {K : ℤ → Matrix (Fin n) (Fin n) ℂ} {M ε : ℝ}

private lemma quad_curvature (hsym : ∀ k, K (-k) = (K k)ᴴ)
    (hrow : ∀ i, curvatureRow S K i ≤ M) (v : Fin n → ℂ) :
    ∑ k ∈ band S, ‖star v ⬝ᵥ (K k *ᵥ v)‖ * phaseCurvature k ≤ M * cellNormSq v := by
  let R (k : ℤ) := (∑ i, (∑ j, ‖K k i j‖) * ‖v i‖ ^ 2) * phaseCurvature k
  have h1 : ∑ k ∈ band S, R k ≤ M * cellNormSq v := by
    unfold R cellNormSq
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro i _
    simpa only [curvatureRow, Finset.sum_mul, mul_right_comm _ (‖v i‖ ^ 2)] using
      mul_le_mul_of_nonneg_right (hrow i) (sq_nonneg (‖v i‖))
  have h2 : 2 * (∑ k ∈ band S, ‖star v ⬝ᵥ (K k *ᵥ v)‖ * phaseCurvature k) ≤
      ∑ k ∈ band S, (R k + R (-k)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    have hc : phaseCurvature (-k) = phaseCurvature k := by simp [phaseCurvature]
    unfold R
    rw [hc, hsym, ← add_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (quad_row _ _) (by unfold phaseCurvature; positivity)
  rw [Finset.sum_add_distrib, band_sum_neg] at h2
  linarith only [h1, h2]

private lemma symbol_quad (S : ℕ) (K : ℤ → Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ)
    (θ : ℝ) : (star v ⬝ᵥ (symbol S K θ *ᵥ v)).re =
      harmonicSum (band S) id (fun k => star v ⬝ᵥ (K k *ᵥ v)) θ := by
  simp only [symbol, sum_mulVec, smul_mulVec, dotProduct_sum, dotProduct_smul, smul_eq_mul,
    Complex.re_sum, harmonicSum, id_eq]

/-- Quadratic form version of the row bound, homogeneous in the test vector. -/
theorem symbol_curvature_bound (hsym : ∀ k, K (-k) = (K k)ᴴ)
    (hrow : ∀ i, curvatureRow S K i ≤ M) {s : ℤ} (hs : s = 1 ∨ s = -1)
    (v : Fin n → ℂ) (t : ℝ) :
    |deriv (deriv (fun x => (star v ⬝ᵥ (symbol S K (stereoTheta s x) *ᵥ v)).re)) t| ≤
      M * cellNormSq v := by
  simp_rw [symbol_quad]
  exact ((harmonic_derivatives _ _ _ hs).2.2 t).trans (quad_curvature hsym hrow v)

/-- With complex coefficients the reflected sample is needed as well. -/
theorem complex_lower_of_grid_curvature {N : ℕ} (hN : 0 < N)
    (hsym : ∀ k, K (-k) = (K k)ᴴ) (hM : 0 ≤ M) (hrow : ∀ i, curvatureRow S K i ≤ M)
    (grid : ∀ s : ℤ, s = 1 ∨ s = -1 → ∀ i : ℕ, i ≤ N → ∀ v : Fin n → ℂ,
      let θ := stereoTheta s (i / (N : ℝ))
      (ε + M / (8 * N ^ 2)) * cellNormSq v ≤ (star v ⬝ᵥ (symbol S K θ *ᵥ v)).re ∧
      (ε + M / (8 * N ^ 2)) * cellNormSq v ≤ (star v ⬝ᵥ (symbol S K (-θ) *ᵥ v)).re)
    (θ : ℝ) (v : Fin n → ℂ) :
    ε * cellNormSq v ≤ (star v ⬝ᵥ (symbol S K θ *ᵥ v)).re := by
  rw [symbol_quad]
  apply harmonic_grid (band S) id (fun j => star v ⬝ᵥ (K j *ᵥ v)) hN
    (mul_nonneg hM (by unfold cellNormSq; positivity))
    (quad_curvature hsym hrow v)
  intro s hs i hi
  have h := grid s hs i hi v
  simp only [symbol_quad, add_mul, div_mul_eq_mul_div] at h
  exact ⟨le_sub_iff_add_le.mpr h.1, le_sub_iff_add_le.mpr h.2⟩

private lemma real_quad_conj (hr : ∀ k i j, conj (K k i j) = K k i j)
    (k : ℤ) (v : Fin n → ℂ) :
    conj (star v ⬝ᵥ (K k *ᵥ v)) = star (star v) ⬝ᵥ (K k *ᵥ star v) := by
  simp only [mulVec, dotProduct, Pi.star_apply, Complex.star_def, map_sum, map_mul, hr]

/-- For a real kernel, conjugating the vector supplies the entire reflected grid.
Taking M equal to the maximum row sum gives the matrix guard of Appendix C.2. -/
theorem hermitian_posDef_of_grid_curvature {N : ℕ} (hN : 0 < N)
    (hsym : ∀ k, K (-k) = (K k)ᴴ) (hr : ∀ k i j, conj (K k i j) = K k i j)
    (hM : 0 ≤ M) (hrow : ∀ i, curvatureRow S K i ≤ M)
    (grid : ∀ s : ℤ, s = 1 ∨ s = -1 → ∀ i : ℕ, i ≤ N → ∀ v : Fin n → ℂ,
      (ε + M / (8 * N ^ 2)) * cellNormSq v ≤
        (star v ⬝ᵥ (symbol S K (stereoTheta s (i / (N : ℝ))) *ᵥ v)).re)
    (θ : ℝ) (v : Fin n → ℂ) :
    ε * cellNormSq v ≤ (star v ⬝ᵥ (symbol S K θ *ᵥ v)).re := by
  apply complex_lower_of_grid_curvature hN hsym hM hrow _ θ v
  intro s hs i hi w
  refine ⟨grid s hs i hi w, ?_⟩
  rw [symbol_quad, harmonic_reflect]
  simp_rw [real_quad_conj hr]
  simpa only [symbol_quad, cellNormSq, Pi.star_apply, norm_star] using grid s hs i hi (star w)

/-- Bordered fiber positivity with an affine-interpolated diagonal entry `c * gridInterp N vals t`
on coordinate `j₀` (Appendix C.2): checking the curvature-guarded lower
bound at the `N + 1` grid endpoints implies the pointwise lower bound throughout `[0, 1]`, because
the piecewise-affine diagonal correction adds zero curvature on each cell. -/
theorem bordered_symbol_posDef_of_affine_grid {N : ℕ} (hN : 0 < N)
    (hsym : ∀ k, K (-k) = (K k)ᴴ)
    (hM : 0 ≤ M) (hrow : ∀ i, curvatureRow S K i ≤ M)
    {s : ℤ} (hs : s = 1 ∨ s = -1) (j₀ : Fin n) (c : ℝ) (vals : ℕ → ℝ)
    (grid : ∀ i : ℕ, i ≤ N → ∀ v : Fin n → ℂ,
      (ε + M / (8 * N ^ 2)) * cellNormSq v ≤
        (star v ⬝ᵥ (symbol S K (stereoTheta s (i / (N : ℝ))) *ᵥ v)).re +
          c * vals i * ‖v j₀‖ ^ 2)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (v : Fin n → ℂ) :
    ε * cellNormSq v ≤
      (star v ⬝ᵥ (symbol S K (stereoTheta s t) *ᵥ v)).re +
        c * gridInterp N vals t * ‖v j₀‖ ^ 2 := by
  let f : ℝ → ℝ := fun x => (star v ⬝ᵥ (symbol S K (stereoTheta s x) *ᵥ v)).re
  let R : ℝ → ℝ := fun g => -(c * g * ‖v j₀‖ ^ 2)
  have hR : ConvexOn ℝ Set.univ R := by
    refine ⟨convex_univ, fun x _ y _ a b _ _ _ => ?_⟩
    simp only [R, smul_eq_mul]
    linarith [show -(c * (a * x + b * y) * ‖v j₀‖ ^ 2) =
      a * -(c * x * ‖v j₀‖ ^ 2) + b * -(c * y * ‖v j₀‖ ^ 2) by ring]
  have hf_eq : f = fun x => harmonicSum (band S) id (fun k => star v ⬝ᵥ (K k *ᵥ v))
      (stereoTheta s x) := funext fun x => symbol_quad S K v (stereoTheta s x)
  obtain ⟨hd, hdd, hcurv⟩ := harmonic_derivatives (band S) id (fun k => star v ⬝ᵥ (K k *ᵥ v)) hs
  rw [← hf_eq] at hd hdd hcurv
  have hMv : 0 ≤ M * cellNormSq v := mul_nonneg hM (by unfold cellNormSq; positivity)
  have hmain := convex_gridInterp_le_of_curvature (f := f) (R := R) (I := Set.univ)
    (vals := vals) (δ := ε * cellNormSq v) hN hMv hR (fun _ _ => Set.mem_univ _)
    hd.continuous.continuousOn (fun x _ => hd x) (fun x _ => hdd x)
    (fun x _ => (hcurv x).trans (quad_curvature hsym hrow v))
    (fun i hi => by
      have hg := grid i hi v
      dsimp only [R, f]
      have hmul : (ε + M / (8 * (N : ℝ) ^ 2)) * cellNormSq v =
          ε * cellNormSq v + M * cellNormSq v / (8 * (N : ℝ) ^ 2) := by ring
      linarith only [hg, hmul])
    ht
  dsimp only [R, f] at hmain
  linarith only [hmain]

/-- Bordered Schur inverse comparison (`lem:branch`, Test 2): if the `(n + 1)`-dimensional bordered
Hermitian quadratic form with upper-left block `B`, border vector `u`, and bottom-right entry `γ`
is bounded below by `ε (‖w‖² + ‖α‖²)`, and `B *ᵥ y = u`, then `Re ⟨u, y⟩ + ε (1 + ‖y‖²) ≤ γ`. -/
theorem bordered_schur_upper_bound {B : Matrix (Fin n) (Fin n) ℂ} (hB : B.IsHermitian)
    {u y : Fin n → ℂ} {γ : ℝ} (hsol : B *ᵥ y = u)
    (hpos : ∀ (w : Fin n → ℂ) (α : ℂ),
      ε * (cellNormSq w + ‖α‖ ^ 2) ≤
        (star w ⬝ᵥ (B *ᵥ w)).re + 2 * (conj α * (star u ⬝ᵥ w)).re + γ * ‖α‖ ^ 2) :
    (star u ⬝ᵥ y).re + ε * (cellNormSq y + 1) ≤ γ := by
  have h := hpos (-y) 1
  have hBy : B *ᵥ (-y) = -u := by rw [mulVec_neg, hsol]
  have h1 : star (-y) ⬝ᵥ (B *ᵥ (-y)) = star y ⬝ᵥ u := by
    rw [hBy, star_neg, neg_dotProduct, dotProduct_neg, neg_neg]
  have h2 : (star y ⬝ᵥ u).re = (star u ⬝ᵥ y).re := by
    have hconj : conj (star u ⬝ᵥ y) = star y ⬝ᵥ u := by
      simp only [dotProduct, Pi.star_apply, Complex.star_def, map_sum, map_mul,
        RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
    rw [← hconj, Complex.conj_re]
  have h3 : (star u ⬝ᵥ (-y)).re = -(star u ⬝ᵥ y).re := by
    rw [dotProduct_neg, Complex.neg_re]
  have hnorm : cellNormSq (-y) = cellNormSq y := by
    simp [cellNormSq]
  have hBunused := hB
  rw [h1, h2, hnorm] at h
  simp only [map_one, one_mul, norm_one, one_pow, mul_one, h3] at h
  linarith only [h]

theorem symbol_isHermitian (hsym : ∀ k, K (-k) = (K k)ᴴ) (S : ℕ) (θ : ℝ) :
    (symbol S K θ).IsHermitian := by
  have hph (k : ℤ) : star (phase k θ) = phase (-k) θ := by
    rw [Complex.star_def, ← phase_neg]
    simp [phase]
  unfold IsHermitian symbol
  rw [conjTranspose_sum]
  simp_rw [conjTranspose_smul, hph, ← hsym]
  exact band_sum_neg S (fun k => phase k θ • K k)

open scoped ComplexOrder in
/-- A strictly positive margin gives positive definiteness in the matrix sense. -/
theorem symbol_posDef_of_lower (hsym : ∀ k, K (-k) = (K k)ᴴ) (hε : 0 < ε)
    {θ : ℝ} (h : ∀ w : Fin n → ℂ,
      ε * cellNormSq w ≤ (star w ⬝ᵥ (symbol S K θ *ᵥ w)).re) :
    (symbol S K θ).PosDef := by
  apply posDef_iff_dotProduct_mulVec_of_complex.mpr
  intro w hw
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
  have hn : 0 < cellNormSq w :=
    Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ _, pow_pos (norm_pos_iff.mpr hi) 2⟩
  exact Complex.pos_iff.mpr ⟨(mul_pos hε hn).trans_le (h w),
    (isHermitian_iff_im_dotProduct_mulVec_eq_zero_of_complex.mp
      (symbol_isHermitian hsym S θ) w).symm⟩

end Fibers

section Parseval

variable {n S : ℕ}

/-- Quadratic form of a block convolution on the integer line. -/
@[expose] def toeplitzQuad (K : ℤ → Matrix (Fin n) (Fin n) ℂ)
    (u : ℤ →₀ (Fin n → ℂ)) : ℂ :=
  ∑ x ∈ u.support, ∑ y ∈ u.support, star (u x) ⬝ᵥ (K (x - y) *ᵥ u y)

/-- Finite Fourier polynomial in the negative exponent convention. -/
@[expose] def uHat (u : ℤ →₀ (Fin n → ℂ)) (θ : ℝ) : Fin n → ℂ :=
  ∑ x ∈ u.support, phase (-x) θ • u x

private def avg (f : ℝ → ℂ) : ℂ :=
  (1 / (2 * (π : ℂ))) * ∫ θ in (0 : ℝ)..2 * π, f θ

private lemma avg_sum {ι : Type*} (A : Finset ι) (f : ι → ℝ → ℂ)
    (hc : ∀ i, Continuous (f i)) :
    avg (fun θ => ∑ i ∈ A, f i θ) = ∑ i ∈ A, avg (f i) := by
  unfold avg
  rw [intervalIntegral.integral_finsetSum (fun i _ => (hc i).intervalIntegrable _ _),
    Finset.mul_sum]

private lemma avg_phase (m : ℤ) (z : ℂ) :
    avg (fun θ => phase m θ * z) = if m = 0 then z else 0 := by
  unfold avg
  rw [intervalIntegral.integral_mul_const]
  by_cases hm : m = 0
  · subst m
    simp [phase, intervalIntegral.integral_const, Complex.real_smul]
    field_simp
  · rw [ite_eq_right hm]
    have he (θ : ℝ) : phase m θ = Complex.exp ((m * Complex.I) * θ) := by
      rw [phase_eq_exp, mul_assoc, mul_comm Complex.I]
    simp_rw [he]
    rw [integral_exp_mul_complex (by simp [hm])]
    have hx : (m : ℂ) * Complex.I * ↑(2 * π) = m * (2 * π * Complex.I) := by
      push_cast
      ring
    rw [hx, Complex.exp_int_mul_two_pi_mul_I]
    simp

private lemma phase_reflect_index (x : ℤ) (θ : ℝ) : phase (-x) (-θ) = phase x θ := by
  simp [phase]

private lemma phase_triple (x y k : ℤ) (θ : ℝ) (z : ℂ) :
    star (phase x θ) * (phase k θ * (phase y θ * z)) =
      phase (k - (x - y)) θ * z := by
  rw [Complex.star_def, ← phase_neg, ← mul_assoc, ← mul_assoc]
  simp only [phase_eq_exp, ← Complex.exp_add]
  push_cast
  congr 2
  ring

private def spectralTerm (K : ℤ → Matrix (Fin n) (Fin n) ℂ) (u : ℤ →₀ (Fin n → ℂ))
    (x y k : ℤ) (θ : ℝ) :=
  phase (k - (x - y)) θ * (star (u x) ⬝ᵥ (K k *ᵥ u y))

private lemma spectral_expansion (S : ℕ) (K : ℤ → Matrix (Fin n) (Fin n) ℂ)
    (u : ℤ →₀ (Fin n → ℂ)) (θ : ℝ) :
    star (uHat u (-θ)) ⬝ᵥ (symbol S K θ *ᵥ uHat u (-θ)) =
      ∑ x ∈ u.support, ∑ y ∈ u.support, ∑ k ∈ band S, spectralTerm K u x y k θ := by
  unfold uHat
  simp_rw [phase_reflect_index, star_sum, star_smul, sum_dotProduct, mulVec_sum, dotProduct_sum]
  unfold symbol
  simp only [sum_mulVec, smul_mulVec, mulVec_smul, dotProduct_sum, dotProduct_smul,
    smul_dotProduct, smul_eq_mul, spectralTerm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [← phase_triple]
  ring

variable {K : ℤ → Matrix (Fin n) (Fin n) ℂ}

private lemma avg_spectralTerm (hK : ∀ k ∉ band S, K k = 0) (u : ℤ →₀ (Fin n → ℂ))
    (x y : ℤ) :
    avg (fun θ => ∑ k ∈ band S, spectralTerm K u x y k θ) =
      star (u x) ⬝ᵥ (K (x - y) *ᵥ u y) := by
  rw [avg_sum (band S) (spectralTerm K u x y) (by intro k; unfold spectralTerm phase; fun_prop)]
  unfold spectralTerm
  simp only [avg_phase, sub_eq_zero, Finset.sum_ite_eq']
  split
  · rfl
  · rename_i hx
    simp [hK _ hx]

private lemma continuous_spectral (S : ℕ) (K : ℤ → Matrix (Fin n) (Fin n) ℂ)
    (u : ℤ →₀ (Fin n → ℂ)) :
    Continuous (fun θ => star (uHat u (-θ)) ⬝ᵥ (symbol S K θ *ᵥ uHat u (-θ))) := by
  simp_rw [spectral_expansion]
  unfold spectralTerm phase
  fun_prop

/-- Parseval with the positive exponent symbol for K(x-y).
The negative exponent convention of uHat requires evaluation at the reflected angle. -/
theorem toeplitzQuad_eq_integral_symbol (hK : ∀ k ∉ band S, K k = 0)
    (u : ℤ →₀ (Fin n → ℂ)) :
    (1 / (2 * (π : ℂ))) * (∫ θ in (0 : ℝ)..2 * π,
      star (uHat u (-θ)) ⬝ᵥ (symbol S K θ *ᵥ uHat u (-θ))) = toeplitzQuad K u := by
  change avg _ = _
  simp_rw [spectral_expansion]
  let F := fun x y θ => ∑ k ∈ band S, spectralTerm K u x y k θ
  have hc (x y : ℤ) : Continuous (F x y) := by unfold F spectralTerm phase; fun_prop
  rw [avg_sum u.support (fun x θ => ∑ y ∈ u.support, F x y θ)
    (fun x => continuous_finsetSum _ fun y _ => hc x y)]
  apply Finset.sum_congr rfl
  intro x _
  rw [avg_sum u.support (F x) (hc x)]
  exact Finset.sum_congr rfl fun y _ => avg_spectralTerm hK u x y

private lemma avg_mono {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g)
    {ε : ℝ} (h : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * π), ε * (f θ).re ≤ (g θ).re) :
    ε * (avg f).re ≤ (avg g).re := by
  have hr (F : ℝ → ℂ) (hF : Continuous F) :
      (avg F).re = 1 / (2 * π) * ∫ θ in (0 : ℝ)..2 * π, (F θ).re := by
    have he := Complex.reCLM.intervalIntegral_comp_comm
      (hF.intervalIntegrable (μ := MeasureTheory.volume) 0 (2 * π))
    simp only [Complex.reCLM_apply] at he
    rw [he, avg, show 1 / (2 * (π : ℂ)) = ↑(1 / (2 * π) : ℝ) by push_cast; rfl,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hr _ hf, hr _ hg, mul_left_comm, ← intervalIntegral.integral_const_mul]
  refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on (by positivity)
    (Continuous.intervalIntegrable (by fun_prop) _ _) (hg.re.intervalIntegrable _ _) h)
    (by positivity)

private def identityKernel (n : ℕ) (k : ℤ) : Matrix (Fin n) (Fin n) ℂ :=
  if k = 0 then 1 else 0

private lemma cell_dot (v : Fin n → ℂ) : (star v ⬝ᵥ v).re = cellNormSq v := by
  simp only [dotProduct, Pi.star_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
    Complex.re_sum, Complex.ofReal_re, Complex.normSq_eq_norm_sq, cellNormSq]

private lemma identity_quad (u : ℤ →₀ (Fin n → ℂ)) :
    (toeplitzQuad (identityKernel n) u).re = ∑ x ∈ u.support, cellNormSq (u x) := by
  rw [toeplitzQuad, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Finset.sum_eq_single_of_mem x hx]
  · simp [identityKernel, cell_dot]
  · intro y _ hy
    simp [identityKernel, sub_ne_zero.mpr (Ne.symm hy)]

/-- The same lower bound holds for the entire finitely supported sequence.
Only the real part is used, so Hermitian symmetry is unnecessary for this implication. -/
theorem blockToeplitz_lower_bound_of_symbol (hK : ∀ k ∉ band S, K k = 0) {ε : ℝ}
    (h : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * π), ∀ w : Fin n → ℂ,
      ε * cellNormSq w ≤ (star w ⬝ᵥ (symbol S K θ *ᵥ w)).re)
    (u : ℤ →₀ (Fin n → ℂ)) :
    ε * (∑ x ∈ u.support, ∑ i, ‖u x i‖ ^ 2) ≤ (toeplitzQuad K u).re := by
  have h0 : ∀ k ∉ band 0, identityKernel n k = 0 := by simp [band, identityKernel]
  have he (θ : ℝ) : symbol 0 (identityKernel n) θ = 1 := by
    simp [symbol, band, identityKernel, phase]
  change ε * (∑ x ∈ u.support, cellNormSq (u x)) ≤ _
  rw [← identity_quad, ← toeplitzQuad_eq_integral_symbol h0, ← toeplitzQuad_eq_integral_symbol hK]
  apply avg_mono (continuous_spectral 0 _ u) (continuous_spectral S _ u)
  intro θ hθ
  rw [he, one_mulVec, cell_dot]
  exact h θ hθ _

theorem blockToeplitz_pos_of_symbol_pos (hK : ∀ k ∉ band S, K k = 0)
    (h : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * π), ∀ w : Fin n → ℂ,
      0 ≤ (star w ⬝ᵥ (symbol S K θ *ᵥ w)).re)
    (u : ℤ →₀ (Fin n → ℂ)) : 0 ≤ (toeplitzQuad K u).re := by
  simpa using blockToeplitz_lower_bound_of_symbol hK (ε := 0)
    (fun θ hθ w => by simpa using h θ hθ w) u

end Parseval

section Spine

/-- A spine site, followed by either an outgoing edge or no edge for the site itself. -/
abbrev SpineKey := List (Fin 4) × Option (Fin 4)

/-- The colors allowed in the initial segment on the distinguished line. -/
@[expose] def onLine (i : Fin 4) : Bool := decide (i = 0 ∨ i = 1)

lemma drop_reduced (l : List (Fin 4)) (hl : isReduced l = true) :
    isReduced (l.dropWhile onLine) = true := by
  induction l with
  | nil => exact hl
  | cons i l ih =>
    rw [List.dropWhile_cons]
    split
    · exact ih (isReduced_tail hl)
    · exact hl

lemma tail_reduced (l : List (Fin 4)) (hl : isReduced l = true) :
    isReduced l.tail = true := by
  cases l with
  | nil => exact hl
  | cons i l => exact isReduced_tail hl

/-- Split a vertex at its first edge of color 2 or 3.
The remaining word is measured from the attached branch root. -/
@[expose] def spineAddress (w : FreeFourInv) : SpineKey × FreeFourInv :=
  let l := w.val.dropWhile onLine
  ((w.val.takeWhile onLine, l.head?), ⟨l.tail, tail_reduced l (drop_reduced _ w.property)⟩)

theorem spineAddress_injective : Function.Injective spineAddress := by
  let join := fun p : SpineKey × FreeFourInv => p.1.1 ++ p.1.2.toList ++ p.2.val
  have hj (w : FreeFourInv) : join (spineAddress w) = w.val := by
    simp only [join, spineAddress, List.append_assoc]
    have he (l : List (Fin 4)) : l.head?.toList ++ l.tail = l := by cases l <;> rfl
    rw [he, List.takeWhile_append_dropWhile]
  intro w v h
  exact Subtype.ext ((hj w).symm.trans ((congrArg join h).trans (hj v)))

theorem spineAddress_offLine (w : FreeFourInv) {i : Fin 4}
    (hi : (spineAddress w).1.2 = some i) : i = 2 ∨ i = 3 := by
  change (w.val.dropWhile onLine).head? = some i at hi
  generalize w.val = l at hi
  induction l with
  | nil => contradiction
  | cons j l ih =>
    rw [List.dropWhile_cons] at hi
    split at hi
    · exact ih hi
    · rename_i h
      simp only [List.head?_cons, Option.some.injEq] at hi
      subst j
      simp [onLine] at h
      omega

theorem spineAddress_inBranch (w : FreeFourInv) {i : Fin 4}
    (hi : (spineAddress w).1.2 = some i) : inBranch i (spineAddress w).2 := by
  have hr := drop_reduced w.val w.property
  change (w.val.dropWhile onLine).head? = some i at hi
  change (w.val.dropWhile onLine).tail.head? ≠ some i
  generalize w.val.dropWhile onLine = l at *
  cases l with
  | nil => contradiction
  | cons j l =>
    simp only [List.head?_cons, Option.some.injEq] at hi
    subst j
    cases l with
    | nil => simp
    | cons a l =>
      simp only [isReduced, Bool.and_eq_true, decide_eq_true_eq] at hr
      simpa using hr.1.symm

/-- The separate branch vectors and the singleton spine sites. -/
@[expose] def spinePieces (v : FreeFourInv →₀ ℝ) : SpineKey →₀ (FreeFourInv →₀ ℝ) :=
  (v.mapDomain spineAddress).curry

theorem spinePieces_support (v : FreeFourInv →₀ ℝ) {p : SpineKey} {i : Fin 4}
    (hi : p.2 = some i) : ∀ w ∈ (spinePieces v p).support, inBranch i w := by
  intro w hw
  have hn := Finsupp.mem_support_iff.mp hw
  change v.mapDomain spineAddress (p, w) ≠ 0 at hn
  obtain ⟨x, hx⟩ := Finsupp.mem_range_of_mapDomain_ne_zero hn
  have he := spineAddress_inBranch x (i := i) (by rw [hx]; exact hi)
  rwa [hx] at he

/-- Keep each site of the line and exactly the designated separators of its branches. -/
@[expose] def spineKept (m : ℕ) (p : SpineKey) (w : FreeFourInv) : Prop :=
  ∀ i, p.2 = some i → isRetained i m w

/-- Vertices carried in the Toeplitz cells. -/
@[expose] def inSpineCells (m : ℕ) (w : FreeFourInv) : Prop :=
  spineKept m (spineAddress w).1 (spineAddress w).2

variable {m n : ℕ}

/-- Pack retained real coordinates into complex cells, padding unused positions with zero.
The labeling is a parameter so either period convention can be used. -/
@[expose] def spineCells (m : ℕ) (label : FreeFourInv → ℤ × Fin n)
    (v : FreeFourInv →₀ ℝ) : ℤ →₀ (Fin n → ℂ) := by
  classical
  exact ((v.filter (inSpineCells m)).mapDomain label).curry.mapRange
    (fun u i => (u i : ℂ)) (by ext; simp)

/-- Norm of the retained coordinates of a single piece, including the spine singleton. -/
@[expose] def keptSq (m : ℕ) (p : SpineKey) (u : FreeFourInv →₀ ℝ) : ℝ := by
  classical
  exact u.sum fun w x => if spineKept m p w then x ^ 2 else 0

private lemma sum_spinePieces (v : FreeFourInv →₀ ℝ)
    (g : SpineKey → FreeFourInv → ℝ → ℝ) :
    (spinePieces v).sum (fun p u => u.sum (g p)) =
      v.sum fun w x => g (spineAddress w).1 (spineAddress w).2 x := by
  unfold spinePieces
  rw [Finsupp.sum_curry_index, Finsupp.sum_mapDomain_index_inj spineAddress_injective]

theorem spineCells_norm {label : FreeFourInv → ℤ × Fin n}
    (hinj : Set.InjOn label {w | inSpineCells m w}) (v : FreeFourInv →₀ ℝ) :
    (∑ x ∈ (spineCells m label v).support, cellNormSq (spineCells m label v x)) =
      (spinePieces v).sum (keptSq m) := by
  classical
  let r := v.filter (inSpineCells m)
  have hr : (r.support : Set FreeFourInv) ⊆ {w | inSpineCells m w} :=
    fun _ hw => (Finset.mem_filter.mp hw).2
  let a := r.mapDomain label
  have hcell (u : Fin n →₀ ℝ) :
      cellNormSq (fun i => (u i : ℂ)) = u.sum (fun _ x => x ^ 2) := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp [cellNormSq]
  change (spineCells m label v).sum (fun _ u => cellNormSq u) = _
  unfold spineCells
  rw [Finsupp.sum_mapRange_index (by simp [cellNormSq])]
  change a.curry.sum (fun _ u => cellNormSq (fun i => (u i : ℂ))) = _
  simp_rw [hcell]
  rw [Finsupp.sum_curry_index a (fun _ _ x => x ^ 2)]
  have he : a.sum (fun _ x => x ^ 2) = r.sum (fun _ x => x ^ 2) := by
    unfold Finsupp.sum a
    rw [Finsupp.mapDomain_support_of_injOn r (hinj.mono hr), Finset.sum_image (hinj.mono hr)]
    exact Finset.sum_congr rfl fun w hw => by rw [Finsupp.mapDomain_apply' _ r hr hinj (hr hw)]
  rw [he]
  unfold keptSq
  rw [sum_spinePieces v (fun p w x => if spineKept m p w then x ^ 2 else 0)]
  unfold r
  rw [Finsupp.sum_filter_index, Finsupp.support_filter, Finset.sum_filter]
  rfl

/-- Original diagonal blocks in the cut, with the spine entries included in the cross form. -/
@[expose] def branchBlock (Q : Fin 4 → (FreeFourInv →₀ ℝ) → ℝ) (p : SpineKey)
    (u : FreeFourInv →₀ ℝ) : ℝ :=
  match p.2 with
  | none => 0
  | some i => Q i u

/-- The replacement K + δI on attached retained sets. -/
@[expose] def retainedBlock (m : ℕ) (δ : ℝ) (R : Fin 4 → (FreeFourInv →₀ ℝ) → ℝ)
    (p : SpineKey) (u : FreeFourInv →₀ ℝ) : ℝ :=
  match p.2 with
  | none => 0
  | some i => R i u + δ * keptSq m p u

private lemma piece_lower {Q R : Fin 4 → (FreeFourInv →₀ ℝ) → ℝ} {δ : ℝ}
    (hbranch : ∀ i (u : FreeFourInv →₀ ℝ), (∀ w ∈ u.support, inBranch i w) →
      δ * (∑ w ∈ u.support, u w ^ 2) + R i u ≤ Q i u)
    (m : ℕ) (v : FreeFourInv →₀ ℝ) (p : SpineKey) :
    let u := spinePieces v p
    δ * (∑ w ∈ u.support, u w ^ 2) + retainedBlock m δ R p u ≤
      branchBlock Q p u + δ * keptSq m p u := by
  classical
  dsimp only [retainedBlock, branchBlock]
  cases hp : p.2 with
  | none =>
    simp [keptSq, spineKept, hp, Finsupp.sum]
  | some i =>
    have hb := hbranch i _ (spinePieces_support v hp)
    linarith only [hb]

private lemma sum_piece_lower {Q R : Fin 4 → (FreeFourInv →₀ ℝ) → ℝ} {δ : ℝ}
    (hbranch : ∀ i (u : FreeFourInv →₀ ℝ), (∀ w ∈ u.support, inBranch i w) →
      δ * (∑ w ∈ u.support, u w ^ 2) + R i u ≤ Q i u)
    (m : ℕ) (v : FreeFourInv →₀ ℝ) :
    δ * (∑ w ∈ v.support, v w ^ 2) + (spinePieces v).sum (retainedBlock m δ R) ≤
      (spinePieces v).sum (branchBlock Q) + δ * (spinePieces v).sum (keptSq m) := by
  have hn := sum_spinePieces v (fun _ _ x => x ^ 2)
  change δ * v.sum (fun _ x => x ^ 2) + _ ≤ _
  rw [← hn, Finsupp.mul_sum, Finsupp.mul_sum, ← Finsupp.sum_add, ← Finsupp.sum_add]
  exact Finset.sum_le_sum fun p _ => piece_lower hbranch m v p

/-- With different margins, the discarded coordinates keep the branch margin δ.
Only the packed coordinates use the fiber margin ε. -/
theorem tree_lower_bound_of_two_margins {S : ℕ} {δ ε : ℝ}
    {Qtree : (FreeFourInv →₀ ℝ) → ℝ} {Q R : Fin 4 → (FreeFourInv →₀ ℝ) → ℝ}
    (hbranch : ∀ i (u : FreeFourInv →₀ ℝ), (∀ w ∈ u.support, inBranch i w) →
      δ * (∑ w ∈ u.support, u w ^ 2) + R i u ≤ Q i u)
    {label : FreeFourInv → ℤ × Fin n} (hinj : Set.InjOn label {w | inSpineCells m w})
    {K : ℤ → Matrix (Fin n) (Fin n) ℂ} (hK : ∀ k ∉ band S, K k = 0)
    (hreplace : ∀ v, Qtree v - (spinePieces v).sum (branchBlock Q) +
        (spinePieces v).sum (retainedBlock m δ R) =
        (toeplitzQuad K (spineCells m label v)).re)
    (hfiber : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * π), ∀ w : Fin n → ℂ,
      ε * cellNormSq w ≤ (star w ⬝ᵥ (symbol S K θ *ᵥ w)).re)
    (v : FreeFourInv →₀ ℝ) : min δ ε * (∑ w ∈ v.support, v w ^ 2) ≤ Qtree v := by
  classical
  have hpieces := sum_piece_lower hbranch m v
  have hline := blockToeplitz_lower_bound_of_symbol hK hfiber (spineCells m label v)
  have hn := spineCells_norm hinj v
  unfold cellNormSq at hn
  rw [hn, ← hreplace] at hline
  have hkept : 0 ≤ (spinePieces v).sum (keptSq m) := by
    rw [← hn]
    positivity
  have hd : (spinePieces v).sum (keptSq m) ≤ ∑ w ∈ v.support, v w ^ 2 := by
    unfold keptSq
    rw [sum_spinePieces v (fun p w x => if spineKept m p w then x ^ 2 else 0)]
    apply Finset.sum_le_sum
    intro w _
    dsimp only
    split
    · exact le_rfl
    · exact sq_nonneg _
  have h1 := mul_le_mul_of_nonneg_right (min_le_left δ ε) (sub_nonneg.mpr hd)
  have h2 := mul_le_mul_of_nonneg_right (min_le_right δ ε) hkept
  linarith only [hpieces, hline, h1, h2]

/-- Finite-support assembly in Lemma 10.2.
The labeling assigns the line and the retained sets to the cells.
The identity hreplace specifies the Toeplitz kernel by replacing only the attached diagonal
blocks, leaving the spine and all cross entries unchanged.
The two tests are the branch recurrence and the uniform lower bound on this symbol.
A common lower bound δ suffices, with no sign restriction on the retained form. -/
theorem tree_lower_bound_of_branch_and_fiber {S : ℕ}
    (Qtree : (FreeFourInv →₀ ℝ) → ℝ)
    (Q_branch K_ret : Fin 4 → (FreeFourInv →₀ ℝ) → ℝ) (δ : ℝ)
    (hQ0 : ∀ i, Q_branch i 0 = 0) (hK0 : ∀ i, K_ret i 0 = 0)
    (hstep : ∀ (i : Fin 4) (v : FreeFourInv →₀ ℝ),
      (∀ w ∈ v.support, inBranch i w) →
      ∃ child : Fin 4 → (FreeFourInv →₀ ℝ),
        (∀ j, j ≠ i → ∀ w ∈ (child j).support, inBranch j w) ∧
        (∀ j, j ≠ i → ∀ w ∈ (child j).support, w.val.length + 1 ≤
          (v.support.sup fun u => u.val.length)) ∧
        (∑ w ∈ v.support, (v w) ^ 2 =
          (v rootWord) ^ 2 +
            ∑ j ∈ Finset.univ.filter (fun j : Fin 4 => j ≠ i),
              ∑ w ∈ (child j).support, (child j w) ^ 2) ∧
        (δ * (v rootWord) ^ 2 +
            ∑ j ∈ Finset.univ.filter (fun j : Fin 4 => j ≠ i),
              (Q_branch j (child j) - K_ret j (child j)) + K_ret i v ≤ Q_branch i v))
    {label : FreeFourInv → ℤ × Fin n} (hinj : Set.InjOn label {w | inSpineCells m w})
    {K : ℤ → Matrix (Fin n) (Fin n) ℂ} (hK : ∀ k ∉ band S, K k = 0)
    (hreplace : ∀ v, Qtree v - (spinePieces v).sum (branchBlock Q_branch) +
        (spinePieces v).sum (retainedBlock m δ K_ret) =
        (toeplitzQuad K (spineCells m label v)).re)
    (hfiber : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * π), ∀ w : Fin n → ℂ,
      δ * cellNormSq w ≤ (star w ⬝ᵥ (symbol S K θ *ᵥ w)).re)
    (v : FreeFourInv →₀ ℝ) : δ * (∑ w ∈ v.support, v w ^ 2) ≤ Qtree v := by
  have hb := branch_depth_induction Q_branch K_ret δ hQ0 hK0 hstep
  simpa only [min_self] using tree_lower_bound_of_two_margins hb hinj hK hreplace hfiber v

end Spine

end Paley.Tree

end

end
