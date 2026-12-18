/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Tree.FiveEighthsCert
public import Paley.Tree.InnerBranchCert
public import Paley.Tree.ExteriorMeanFourthMoment
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The two-copy test for a clique state at five eighths

The interior rows have a probability law.
The exterior measure need not be finite.
We integrate the two Schur bounds using only the moments in Section 14.
The finite cubic estimate has two error terms, which we track separately in the limit.
-/

public section

namespace Paley.Tree

open Matrix MeasureTheory Filter
open scoped Topology

section Pointwise

private theorem fiveCert_schur {t : ℝ} (ht : t ∈ Set.Icc (-2 : ℝ) 2)
    {J : Matrix (Fin 4) (Fin 2) ℝ} {K : Matrix (Fin 2) (Fin 2) ℝ}
    (h : (twoCopiesOuter (fiveCertQ t) fiveCertR fiveCertH J K - fiveCertSlack • 1).PosDef)
    (u : Fin 2 → ℝ) :
    fiveCertSlack * (u ⬝ᵥ u) ≤ fiveCertEnergy t (J *ᵥ u) + u ⬝ᵥ K *ᵥ u := by
  have hR : fiveCertRᵀ = fiveCertR := isHermitian_iff_isSymm.mp fiveCertR_posDef.isHermitian
  have hQ := (fiveCertQ_posDef ht.1 ht.2).isUnit
  have hi := (fiveCertQ t).mul_nonsing_inv ((fiveCertQ t).isUnit_iff_isUnit_det.mp hQ)
  refine twoCopies_outer_schur hR hi ?_ u
  intro v x
  have hv : 0 ≤ v ⬝ᵥ v := by simpa only [star_trivial] using dotProduct_self_star_nonneg v
  have hp := h.posSemidef.dotProduct_mulVec_nonneg (Sum.elim v x)
  rw [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul,
    smul_eq_mul, sumElim_dotProduct_sumElim, sub_nonneg] at hp
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hv) fiveCertSlack_pos.le).trans hp

/-- The interior Schur bound retains the slack on both coordinates. -/
theorem fiveCert_interior_energy_slack {t : ℝ} (ht : t ∈ Set.Icc (-2 : ℝ) 2) (m : ℝ) :
    fiveCertSlack * (1 + m ^ 2) ≤ fiveCertEnergy t ![1, t - 5 / 8, 5 / 8, 5 / 8 * m] +
      ![1, m] ⬝ᵥ fiveCertK t *ᵥ ![1, m] := by
  have h := fiveCert_schur ht (fiveCert_interior_posDef ht.1 ht.2) ![1, m]
  rw [twoCopiesW_mulVec, show ![1, m] ⬝ᵥ ![1, m] = 1 + m ^ 2 by
    simp [dotProduct, Fin.sum_univ_two, sq]] at h
  exact h

/-- A uniform positive margin suffices on the probability space of interior rows. -/
theorem fiveCert_interior_energy_ge {t : ℝ} (ht : t ∈ Set.Icc (-2 : ℝ) 2) (m : ℝ) :
    fiveCertSlack - ![1, m] ⬝ᵥ fiveCertK t *ᵥ ![1, m] ≤
      fiveCertEnergy t ![1, t - 5 / 8, 5 / 8, 5 / 8 * m] := by
  exact sub_le_iff_le_add.mpr ((le_mul_of_one_le_right fiveCertSlack_pos.le
    (le_add_of_nonneg_right (sq_nonneg m))).trans (fiveCert_interior_energy_slack ht m))

/-- The exterior bound uses only the three moments of the exterior rows. -/
theorem fiveCert_exterior_energy_ge {s : ℝ} (hs : s ∈ Set.Icc (-2 : ℝ) 2) (w w' : ℝ) :
    fiveCertPars 2 * w ^ 2 + fiveCertPars 3 * (s * w ^ 2) + 2 * fiveCertPars 4 * (w * w') ≤
      fiveCertEnergy s ![0, 0, w, w'] := by
  have h := fiveCert_schur hs (fiveCert_exterior_posDef hs.1 hs.2) ![w, w']
  rw [twoCopiesY_mulVec, neg_mulVec, dotProduct_neg, fiveCertB, twoCopiesB_quad,
    ← sub_eq_add_neg] at h
  have hn : 0 ≤ ![w, w'] ⬝ᵥ ![w, w'] := by
    simpa only [star_trivial] using dotProduct_self_star_nonneg ![w, w']
  exact sub_nonneg.mp ((mul_nonneg fiveCertSlack_pos.le hn).trans h)

/-- Coefficients of the five monomials whose integrals are known. -/
theorem fiveCertK_quad_expand (t m : ℝ) :
    ![1, m] ⬝ᵥ fiveCertK t *ᵥ ![1, m] =
      (fiveCertPars 2 * (1 - (5 / 8) ^ 2) / 4 - fiveCertPars 1) +
      (fiveCertPars 2 * 3 * (5 / 8) / 4 + fiveCertPars 4 * (1 - (5 / 8) ^ 2) / 2 -
        fiveCertPars 0 + fiveCertPars 5) * (t - 5 / 8) +
      (-fiveCertPars 5) * m +
      (3 * (5 / 8) * fiveCertPars 4 / 2 - fiveCertPars 6) * (m * (t - 5 / 8)) +
      fiveCertPars 6 * m ^ 2 := by
  rw [fiveCertK, twoCopiesK_quad, twoCopiesKScalar]
  ring

end Pointwise

section Laws

variable {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Γ}
  {t m : Ω → ℝ} {s w w' : Γ → ℝ} {d J : ℝ}

/-- The mixed moment is integrable by spectral support.
The two pairs of equal moments cancel the coefficients of the last two free parameters. -/
theorem fiveCertK_integral (ht : ∀ᵐ ω ∂μ, t ω ∈ Set.Icc (-2 : ℝ) 2)
    (it : Integrable t μ) (im : Integrable m μ) (imm : Integrable (fun ω => m ω ^ 2) μ)
    (hD : ∫ ω, t ω - 5 / 8 ∂μ = d) (hm : ∫ ω, m ω ∂μ = d)
    (hmD : ∫ ω, m ω * (t ω - 5 / 8) ∂μ = J) (hmm : ∫ ω, m ω ^ 2 ∂μ = J) :
    Integrable (fun ω => ![1, m ω] ⬝ᵥ fiveCertK (t ω) *ᵥ ![1, m ω]) μ ∧
    (∫ ω, ![1, m ω] ⬝ᵥ fiveCertK (t ω) *ᵥ ![1, m ω] ∂μ) =
      fiveCertPars 2 * (1 - (5 / 8) ^ 2 + 3 * (5 / 8) * d) / 4 +
        fiveCertPars 4 * (1 - (5 / 8) ^ 2) * d / 2 - fiveCertPars 0 * d - fiveCertPars 1 +
        3 * (5 / 8) * fiveCertPars 4 * J / 2 := by
  have iD : Integrable (fun ω => t ω - 5 / 8) μ := it.sub (integrable_const _)
  have imD : Integrable (fun ω => m ω * (t ω - 5 / 8)) μ := by
    refine im.mul_bdd (c := 3) iD.aestronglyMeasurable (ht.mono fun ω h => ?_)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith only [h.1, h.2]
  simp_rw [fiveCertK_quad_expand]
  have i₀ := integrable_const (μ := μ) (fiveCertPars 2 * (1 - (5 / 8) ^ 2) / 4 - fiveCertPars 1)
  have i₁ := iD.const_mul (fiveCertPars 2 * 3 * (5 / 8) / 4 +
    fiveCertPars 4 * (1 - (5 / 8) ^ 2) / 2 - fiveCertPars 0 + fiveCertPars 5)
  have i₂ := im.const_mul (-fiveCertPars 5)
  have i₃ := imD.const_mul (3 * (5 / 8) * fiveCertPars 4 / 2 - fiveCertPars 6)
  have i₄ := imm.const_mul (fiveCertPars 6)
  have i₀₁ := i₀.fun_add i₁
  have i₀₂ := i₀₁.fun_add i₂
  have i₀₃ := i₀₂.fun_add i₃
  refine ⟨i₀₃.fun_add i₄, ?_⟩
  rw [integral_add i₀₃ i₄, integral_add i₀₂ i₃, integral_add i₀₁ i₂, integral_add i₀ i₁]
  simp only [integral_const_mul, integral_const, probReal_univ, one_smul, hD, hm, hmD, hmm]
  ring

/-- The two-column energy inequality is incompatible with the face moments and
the exterior mean estimate at five eighths.
Only the interior law is normalized. -/
theorem fiveCert_measure_contradiction
    (ht : ∀ᵐ ω ∂μ, t ω ∈ Set.Icc (-2 : ℝ) 2)
    (it : Integrable t μ) (im : Integrable m μ) (imm : Integrable (fun ω => m ω ^ 2) μ)
    (iint : Integrable (fun ω => fiveCertEnergy (t ω) ![1, t ω - 5 / 8, 5 / 8, 5 / 8 * m ω]) μ)
    (hD : ∫ ω, t ω - 5 / 8 ∂μ = d) (hm : ∫ ω, m ω ∂μ = d)
    (hmD : ∫ ω, m ω * (t ω - 5 / 8) ∂μ = J) (hmm : ∫ ω, m ω ^ 2 ∂μ = J) (hd : 0 ≤ d)
    (hs : ∀ᵐ γ ∂ν, s γ ∈ Set.Icc (-2 : ℝ) 2)
    (iww : Integrable (fun γ => w γ ^ 2) ν) (iww' : Integrable (fun γ => w γ * w' γ) ν)
    (isww : Integrable (fun γ => s γ * w γ ^ 2) ν)
    (iext : Integrable (fun γ => fiveCertEnergy (s γ) ![0, 0, w γ, w' γ]) ν)
    (hww : ∫ γ, w γ ^ 2 ∂ν = (1 - (5 / 8) ^ 2 + 3 * (5 / 8) * d) / 4)
    (hww' : ∫ γ, w γ * w' γ ∂ν = (1 - (5 / 8) ^ 2) * d / 4 + 3 * (5 / 8) * J / 4)
    (hw : -3 * (5 / 8) * d / 4 - 38 / 100 * Real.sqrt d ≤ ∫ γ, s γ * w γ ^ 2 ∂ν)
    (htotal : (∫ ω, fiveCertEnergy (t ω) ![1, t ω - 5 / 8, 5 / 8, 5 / 8 * m ω] ∂μ) +
      (∫ γ, fiveCertEnergy (s γ) ![0, 0, w γ, w' γ] ∂ν) ≤ 0) : False := by
  obtain ⟨iK, hK⟩ := fiveCertK_integral ht it im imm hD hm hmD hmm
  have hi := integral_mono_ae ((integrable_const fiveCertSlack).sub' iK) iint
    (ht.mono fun ω h => fiveCert_interior_energy_ge h (m ω))
  rw [integral_sub (integrable_const _) iK, integral_const, probReal_univ, one_smul, hK,
    sub_eq_neg_add] at hi
  have ia := iww.const_mul (fiveCertPars 2)
  have ib := isww.const_mul (fiveCertPars 3)
  have ix := iww'.const_mul (2 * fiveCertPars 4)
  have he := integral_mono_ae ((ia.fun_add ib).fun_add ix) iext
    (hs.mono fun γ h => fiveCert_exterior_energy_ge h (w γ) (w' γ))
  rw [integral_add (ia.fun_add ib) ix, integral_add ia ib, integral_const_mul,
    integral_const_mul, integral_const_mul, hww, hww'] at he
  obtain ⟨hp, hβ, hdisc⟩ := fiveCert_pars_valid
  rw [add_comm] at htotal
  exact twoWeight_contradiction (a := fiveCertPars 2) (x := fiveCertPars 4) (J := J)
    hp hβ hd fiveCertSlack_pos hdisc.le hw he hi htotal

section Cubic

open Spectral

variable {ι : Type*} {l : Filter ι} [l.NeBot] {K : ι → Type*}
  [∀ i, Field (K i)] [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
  {S E : ∀ i, Finset (Option (K i))} {δ : ι → ℝ} {R B : ℝ}
  (hq : ∀ i, Fintype.card (K i) % 4 = 1) (hn : ∀ i, 2 ≤ (S i).card)
  (hc : ∀ i, ∀ a ∈ S i, ∀ b ∈ S i, a ≠ b → projConfR (K i) a b = 1)
  (hE : ∀ i, Disjoint (E i) (S i)) (hδ : ∀ i, 0 ≤ δ i)
  (he : ∀ i, ∀ z ∈ E i, |cliqueSignSum (K i) (S i) z| ≤ δ i * (S i).card)
  (hcut : Tendsto δ l (𝓝 0))
  (hfourth : ∀ᶠ i in l, centeredFourthTotal (K i) (S i) / (Fintype.card (K i) : ℝ) ≤ B)
  (hexcess : Tendsto (fun i =>
    max (extCubicRemainder (K i) (S i) (E i) / (Fintype.card (K i) : ℝ) -
      (4 - (5 / 8) ^ 2)) 0) l (𝓝 0))
  (hH : Tendsto (fun i => extBiasMoment (K i) (S i) (S i)ᶜ) l (𝓝 (5 / 8 * d)))
  (hR : Tendsto (fun i => extCubicTerm (K i) (S i) (S i)ᶜ) l (𝓝 R))

include hq hn hc hE hδ he hcut hfourth hexcess hH hR

/-- Pass the finite split to the limit along a family of cliques.
The small rows cost at most the cutoff times a bounded factor.
On the other rows the excess over `4 - (5/8)²` tends to zero by hypothesis. -/
theorem fiveEighths_cubic_limit : |R| ≤ 38 / 100 * Real.sqrt d := by
  have hsmall := (hcut.mul_const (Real.sqrt B)).div_const 4
  have hmain := (hH.div_const (5 / 8)).sqrt.const_mul (38 / 100)
  have hlarge := (hH.mul hexcess).sqrt.div_const 4
  have hbound := hsmall.add (hmain.add hlarge)
  rw [zero_mul, zero_div, zero_add, mul_zero, Real.sqrt_zero, zero_div, add_zero,
    show (5 / 8 : ℝ) * d / (5 / 8) = d by ring] at hbound
  refine le_of_tendsto_of_tendsto hR.abs hbound (hfourth.mono fun i hi => ?_)
  refine (ext_cubic_split_038 (hq i) (hn i) (hc i) (hE i) (hδ i) (he i)).trans ?_
  exact add_le_add (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hi) (hδ i)) (by norm_num)) le_rfl

/-- The exterior mean estimate also applies when the linear contribution
is only bounded below by `-3cd/4`, as in the proof of Lemma 14.2. -/
theorem fiveEighths_exterior_mean {W₀ : ℝ} (hW : -3 * (5 / 8) * d / 4 + R ≤ W₀) :
    -3 * (5 / 8) * d / 4 - 38 / 100 * Real.sqrt d ≤ W₀ := by
  have h := fiveEighths_cubic_limit hq hn hc hE hδ he hcut hfourth hexcess hH hR
  rw [sub_eq_add_neg]
  exact (add_le_add le_rfl (abs_le.mp h).1).trans hW

/-- The two-column contradiction with the exterior mean decomposed into its
linear part and the limit of the finite cubic terms. -/
theorem fiveEighths_state_contradiction
    (ht : ∀ᵐ ω ∂μ, t ω ∈ Set.Icc (-2 : ℝ) 2)
    (it : Integrable t μ) (im : Integrable m μ) (imm : Integrable (fun ω => m ω ^ 2) μ)
    (iint : Integrable (fun ω => fiveCertEnergy (t ω) ![1, t ω - 5 / 8, 5 / 8, 5 / 8 * m ω]) μ)
    (hD : ∫ ω, t ω - 5 / 8 ∂μ = d) (hm : ∫ ω, m ω ∂μ = d)
    (hmD : ∫ ω, m ω * (t ω - 5 / 8) ∂μ = J) (hmm : ∫ ω, m ω ^ 2 ∂μ = J) (hd : 0 ≤ d)
    (hs : ∀ᵐ γ ∂ν, s γ ∈ Set.Icc (-2 : ℝ) 2)
    (iww : Integrable (fun γ => w γ ^ 2) ν) (iww' : Integrable (fun γ => w γ * w' γ) ν)
    (isww : Integrable (fun γ => s γ * w γ ^ 2) ν)
    (iext : Integrable (fun γ => fiveCertEnergy (s γ) ![0, 0, w γ, w' γ]) ν)
    (hww : ∫ γ, w γ ^ 2 ∂ν = (1 - (5 / 8) ^ 2 + 3 * (5 / 8) * d) / 4)
    (hww' : ∫ γ, w γ * w' γ ∂ν = (1 - (5 / 8) ^ 2) * d / 4 + 3 * (5 / 8) * J / 4)
    (hW : -3 * (5 / 8) * d / 4 + R ≤ ∫ γ, s γ * w γ ^ 2 ∂ν)
    (htotal : (∫ ω, fiveCertEnergy (t ω) ![1, t ω - 5 / 8, 5 / 8, 5 / 8 * m ω] ∂μ) +
      (∫ γ, fiveCertEnergy (s γ) ![0, 0, w γ, w' γ] ∂ν) ≤ 0) : False := by
  refine fiveCert_measure_contradiction ht it im imm iint hD hm hmD hmm hd hs
    iww iww' isww iext hww hww' ?_ htotal
  exact fiveEighths_exterior_mean hq hn hc hE hδ he hcut hfourth hexcess hH hR hW

end Cubic

end Laws

open Degree8 in
/-- The inner branch tests, the two outer block tests and the exclusion of a
measure law at five eighths.
Passing from cliques to the moment and energy hypotheses is a separate step. -/
theorem fiveEighths_certificate_bundle :
    (0 ≤ gam ∧ 0 < eta ∧ 0 ≤ lam ∧ 0 < m0 ∧ 0 < m2 ∧ m1 ^ 2 < m0 * m2 ∧ 0 < r ∧
      r * b' = b ∧ r * lam' = lam + eta * (gam * m0 + 2 * m1) ∧
      r * z' = z - m2 - gam * m1 - (gam ^ 2 + eta ^ 2) * m0 / 4) ∧
    (of fun i j : Fin 22 => S i.val j.val).PosDef ∧ branchTest.PosDef ∧
    (((r : ℝ) • (of fun i j : Fin 22 => S i.val j.val)).PosDef ∧
      ((r : ℝ) • branchTest).PosDef) ∧
    (fiveCertM⁻¹ - fiveCertRplus).PosDef ∧
    (fiveCertP.PosDef ∧ fiveCertN.PosDef) ∧ fiveCertR.PosDef ∧ 0 < fiveCertSlack ∧
    (fiveCertR - (Matrix.of fun i j => ∫ t in (-2 : ℝ)..2,
      fiveCertQ t i j * Quartet.semicircleDensity t) - fiveCertSlack • 1).PosDef ∧
    (∀ t ∈ Set.Icc (-2 : ℝ) 2, (fiveCertQ t).PosDef ∧
      (twoCopiesOuter (fiveCertQ t) fiveCertR fiveCertH (twoCopiesW (5 / 8) t) (fiveCertK t) -
        fiveCertSlack • 1).PosDef ∧
      (twoCopiesOuter (fiveCertQ t) fiveCertR fiveCertH twoCopiesY (-fiveCertB t) -
        fiveCertSlack • 1).PosDef) ∧
    (∀ {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
      {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Γ}
      {t m : Ω → ℝ} {s w w' : Γ → ℝ} {d J : ℝ},
      (∀ᵐ ω ∂μ, t ω ∈ Set.Icc (-2 : ℝ) 2) →
      Integrable t μ → Integrable m μ → Integrable (fun ω => m ω ^ 2) μ →
      Integrable (fun ω => fiveCertEnergy (t ω) ![1, t ω - 5 / 8, 5 / 8, 5 / 8 * m ω]) μ →
      (∫ ω, t ω - 5 / 8 ∂μ) = d → (∫ ω, m ω ∂μ) = d →
      (∫ ω, m ω * (t ω - 5 / 8) ∂μ) = J → (∫ ω, m ω ^ 2 ∂μ) = J → 0 ≤ d →
      (∀ᵐ γ ∂ν, s γ ∈ Set.Icc (-2 : ℝ) 2) →
      Integrable (fun γ => w γ ^ 2) ν → Integrable (fun γ => w γ * w' γ) ν →
      Integrable (fun γ => s γ * w γ ^ 2) ν →
      Integrable (fun γ => fiveCertEnergy (s γ) ![0, 0, w γ, w' γ]) ν →
      (∫ γ, w γ ^ 2 ∂ν) = (1 - (5 / 8) ^ 2 + 3 * (5 / 8) * d) / 4 →
      (∫ γ, w γ * w' γ ∂ν) = (1 - (5 / 8) ^ 2) * d / 4 + 3 * (5 / 8) * J / 4 →
      -3 * (5 / 8) * d / 4 - 38 / 100 * Real.sqrt d ≤ (∫ γ, s γ * w γ ^ 2 ∂ν) →
      (∫ ω, fiveCertEnergy (t ω) ![1, t ω - 5 / 8, 5 / 8, 5 / 8 * m ω] ∂μ) +
        (∫ γ, fiveCertEnergy (s γ) ![0, 0, w γ, w' γ] ∂ν) ≤ 0 → False) := by
  exact ⟨degree8_outer_params_valid, degree8_branchStiffness_posDef, degree8_branchTest_posDef,
    degree8_normalized_posDef, fiveCertRplus_lt_exact, fiveCert_weights_posDef, fiveCertR_posDef,
    fiveCertSlack_pos, fiveCert_integral_posDef,
    fun _ ht => ⟨fiveCertQ_posDef ht.1 ht.2, fiveCert_interior_posDef ht.1 ht.2,
      fiveCert_exterior_posDef ht.1 ht.2⟩, @fiveCert_measure_contradiction⟩

end Paley.Tree

end
