/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinBoundUnconditional
public import Paley.FreeProb.CliqueBocaFrameBridge
public import Paley.FreeProb.QuartetWordExpansion
public import Paley.FreeProb.TwoCopiesRowLimitBridge
import Mathlib.Tactic

/-!
# Unconditional Mellin-Discharged Bridges and Low-Degree Moment Calibration

Discharges every `Quartet.MellinUniformBound` and `Higher.NontrivialMellinBound` hypothesis across
the quartet, free-probability, and Boca-dilation bridges using the unconditional uniform Mellin
bound `Paley.Arithmetic.MellinBound.mellinUniformBound_unconditional`, and establishes
unconditional finite-field moment calibration at degrees `j = 1` and `j = 2`:

* Section 1 (`UnconditionalMellinBridges`): proves unconditional operator-norm bounds
 (`matOpNormLe_opB1_unconditional`, `matOpNormLe_forcingY_unconditional`,
 `forcingNormBound_unconditional`, `matOpNormLe_signOp_unconditional`,
 `abs_eigenvalue_signOp_le_unconditional`, `matOpNormLe_cleanQuartetB_unconditional`,
 `matOpNormLe_cleanSignOp_unconditional`), unconditional mixed-form decay
 (`mixedFormVanishes_opB1_unconditional`, `mixedFormVanishes_unconditional`), unconditional
 edge-to-clique and moment-to-clique bridges for Table 1 Rows 5, 6, 7, 10, and 12
 (`exists_quartetFreeMoment_measure_of_tendsto_unconditional`,
 `cliqueBound_c68634297_of_moment_conv`, `paleyCliqueConst_lt_c68634297_of_cleanSignOp_conv`,
 `paleyCliqueConst_lt_c68634297_of_bCount_conv`, `paleyCliqueConst_lt_c68634297_of_word_conv`,
 `paleyCliqueConst_lt_fiveEighths_of_quartet_and_energy`,
 `cliqueBound_c66605_of_boca_unconditional`).
* Section 2 (`FirstMomentCalibration`): collapses `cleanSignOp K b ^ j` to a single leading
 `signProj` for all `j ≥ 1`, proves pointwise Hasse bounds `≤ 3 / (2 √p)` on the entries of
 `opB0` and `opB1` and `≤ 15 / (4 √p)` on `localX ^ 2 - (1 / 4) • 1`, and proves unconditional
 `O(1 / √p)` convergence of the first moment (`j = 1`) for both `cleanSignOp` and
 `Quartet.signOp (Quartet.qParamB : ℝ) 0 0 0 p` to `quartetFreeMoment 1 = 0`.
* Section 3 (`SecondMomentIdentities`): proves the exact finite-field Frobenius identity
 `((opB1 K) ^ 2).trace = ((opB0 K) ^ 2).trace`, the exact signed-Frobenius formula for
 `(opB0 K * opB1 K).trace`, the `O(1 / q)` comparison between
 `((localX K ^ 2 - (1 / 4) • 1) ^ 2).trace / |D|` and `((opB0 K) ^ 2).trace / |D|`, the
 unconditional `O(1 / p)` comparison for `(rawQuartetA * rawQuartetB).trace / |D|`, the combined
 `O(1 / p)` second-moment reduction for `(rawQuartetA + rawQuartetB) ^ 2`, and the unconditional
 bound `0 ≤ ((opB0 (ZMod p)) ^ 2).trace / |D| ≤ 9 / 16`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.FreeProb.QuartetUnconditionalMellin

open MeasureTheory Filter
open scoped Matrix Topology

local notation "M₆" => quartetConcreteModel
local notation "β₆" => (Quartet.qParamBeta : ℝ)

/-! ## Section 1: Unconditional Mellin-discharged quartet, Row 5, Row 7, and Row 12 bridges -/

section UnconditionalMellinBridges

/-- Unconditional specialization of `mellinUniformBound_unconditional` to nontrivial characters
(`η ^ 2 ≠ 1`), discharging `Higher.NontrivialMellinBound`. -/
theorem nontrivialMellinBound_unconditional : Higher.NontrivialMellinBound := by
  intro p _ hp4 _ η _
  exact Arithmetic.MellinBound.mellinUniformBound_unconditional p hp4 η

/-- Unconditional Euclidean operator-norm bound `‖B₁‖_{2→2} ≤ 3 / 2` over every prime field
`ZMod p` with `p ≡ 1 (mod 4)`. -/
theorem matOpNormLe_opB1_unconditional (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1) :
    Quartet.matOpNormLe (Quartet.opB1 (ZMod p)) (3 / 2) :=
  Quartet.matOpNormLe_opB1 (by simpa [ZMod.card] using hp4)
    (Arithmetic.MellinBound.mellinUniformBound_unconditional p hp4)

/-- Unconditional Euclidean operator-norm bound on `forcingY (ZMod p) b lam gam eta` for all
parameters `b, lam, gam, eta : ℝ` and all primes `p ≡ 1 (mod 4)`. -/
theorem matOpNormLe_forcingY_unconditional (b lam gam eta : ℝ) (p : ℕ) [Fact p.Prime]
    (hp4 : p % 4 = 1) :
    Quartet.matOpNormLe (Quartet.forcingY (ZMod p) b lam gam eta)
      (|1 - b| * 3 + |b| * (3 / 2) + |lam| + |gam| * 2 + |eta| * 4) :=
  Quartet.matOpNormLe_forcingY (by simpa [ZMod.card] using hp4)
    (Arithmetic.MellinBound.mellinUniformBound_unconditional p hp4)
    (Arithmetic.legendre_hasse_bound hp4) b lam gam eta

/-- Unconditional uniform operator-norm bound `Quartet.ForcingNormBound b lam gam eta` for
arbitrary parameters `b, lam, gam, eta : ℝ`. -/
theorem forcingNormBound_unconditional (b lam gam eta : ℝ) :
    Quartet.ForcingNormBound b lam gam eta :=
  Quartet.forcingNormBound_of_bounds Arithmetic.MellinBound.mellinUniformBound_unconditional
    Arithmetic.legendreHasseBound_proved

/-- Unconditional Euclidean operator-norm bound on `Quartet.signOp b lam gam eta p`. -/
theorem matOpNormLe_signOp_unconditional (b lam gam eta : ℝ) (p : ℕ) [Fact p.Prime]
    (hp4 : p % 4 = 1) :
    Quartet.matOpNormLe (Quartet.signOp b lam gam eta p)
      (QuartetFreeMoments.signOpRadius b lam gam eta) :=
  QuartetFreeMoments.matOpNormLe_signOp Arithmetic.MellinBound.mellinUniformBound_unconditional
    b lam gam eta p hp4

/-- Unconditional prime-independent eigenvalue bound for `Quartet.signOp b lam gam eta p`. -/
theorem abs_eigenvalue_signOp_le_unconditional (b lam gam eta : ℝ) (p : ℕ) [Fact p.Prime]
    (hp4 : p % 4 = 1) (i : Spectral.localSet (ZMod p)) :
    |(Quartet.signOp_isHermitian (b := b) (lam := lam) (gam := gam) (eta := eta) hp4).eigenvalues
        i| ≤ QuartetFreeMoments.signOpRadius b lam gam eta :=
  QuartetFreeMoments.abs_eigenvalue_signOp_le
    Arithmetic.MellinBound.mellinUniformBound_unconditional b lam gam eta p hp4 i

/-- Unconditional Euclidean operator-norm bound on `cleanQuartetB (ZMod p) b`. -/
theorem matOpNormLe_cleanQuartetB_unconditional (b : ℝ) (p : ℕ) [Fact p.Prime]
    (hp4 : p % 4 = 1) :
    Quartet.matOpNormLe (QuartetWordExpansion.cleanQuartetB (ZMod p) b) (|b| * (3 / 2)) :=
  QuartetWordExpansion.matOpNormLe_cleanQuartetB
    Arithmetic.MellinBound.mellinUniformBound_unconditional b p hp4

/-- Unconditional Euclidean operator-norm bound on `cleanSignOp (ZMod p) b`. -/
theorem matOpNormLe_cleanSignOp_unconditional (b : ℝ) (p : ℕ) [Fact p.Prime]
    (hp4 : p % 4 = 1) :
    Quartet.matOpNormLe (QuartetWordExpansion.cleanSignOp (ZMod p) b)
      (QuartetFreeMoments.signOpRadius b 0 0 0) :=
  QuartetWordExpansion.matOpNormLe_cleanSignOp
    Arithmetic.MellinBound.mellinUniformBound_unconditional b p hp4

/-- Unconditional vanishing of the mixed mean for `opB1` on large prime-field cliques. -/
theorem mixedFormVanishes_opB1_unconditional {c₀ : ℝ} (hc₀ : 0 < c₀) :
    Quartet.MixedMeanVanishes c₀ (fun p _ => Quartet.opB1 (ZMod p)) :=
  Quartet.mixedFormVanishes_opB1 hc₀ Arithmetic.MellinBound.mellinUniformBound_unconditional

/-- Unconditional mixed-form decay (`lem:mixed`) for `forcingY` on large prime-field cliques,
for arbitrary parameters `b, lam, gam, eta, z` and `c₀ > 0`. -/
theorem mixedFormVanishes_unconditional {b lam gam eta z c₀ : ℝ} (hc₀ : 0 < c₀) :
    Quartet.MixedFormVanishes b lam gam eta z c₀ :=
  Quartet.mixedFormVanishes_of_bounds hc₀ Arithmetic.MellinBound.mellinUniformBound_unconditional
    Arithmetic.legendreHasseBound_proved

/-- Unconditional Row 5 (`0.68634297`) bound from `SignSpaceEdgeAt` alone. -/
theorem cliqueBound_c68634297_quartet_of_edge_unconditional
    (hedge : Quartet.SignSpaceEdgeAt (Quartet.qParamB : ℝ) 0 0 0 (35330 / 100000 : ℝ)) :
    paleyCliqueConst ≤ ((Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) : ℝ) : EReal) ∧
      Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) < (68634297 / 100000000 : ℝ) :=
  Quartet.cliqueBound_c68634297_quartet_of_edge_mellin
    Arithmetic.MellinBound.mellinUniformBound_unconditional hedge

/-- Unconditional Row 6 (`0.68030`) bound from `SignSpaceEdgeAt` alone. -/
theorem cliqueBound_c68030_linear_of_edge_unconditional
    (hedge : Quartet.SignSpaceEdgeAt (572792982099 / 1000000000000 : ℝ)
      (7389505918 / 1000000000000 : ℝ) 0 0 (35211 / 100000 : ℝ)) :
    paleyCliqueConst < ((68030 / 100000 : ℝ) : EReal) :=
  Quartet.cliqueBound_c68030_linear_of_edge_mellin
    Arithmetic.MellinBound.mellinUniformBound_unconditional hedge

/-- Unconditional Row 7 (`0.66605`) bound from `SignSpaceEdgeAt` alone. -/
theorem cliqueBound_c66605_dilation_of_edge_unconditional
    (hedge : Quartet.SignSpaceEdgeAt (608788268242 / 1000000000000 : ℝ)
      (18185 / 1000000000000 : ℝ)
      ((13878429826 / 1000000000000 : ℝ) / (1497 / 1000 : ℝ))
      ((92075206593 / 1000000000000 : ℝ) / (1497 / 1000 : ℝ))
      (393460531394 / 1000000000000 : ℝ)) :
    paleyCliqueConst < ((66605 / 100000 : ℝ) : EReal) :=
  Quartet.cliqueBound_c66605_dilation_of_edge_bounds
    Arithmetic.MellinBound.mellinUniformBound_unconditional
    Arithmetic.legendreHasseBound_proved hedge

/-- Unconditional Row 10 (`0.64180`) bound from `SignSpaceEdgeAt` alone. -/
theorem cliqueBound_c64180_semicircle_of_edge_unconditional
    (hedge : Quartet.SignSpaceEdgeAt (608788268242 / 1000000000000 : ℝ)
      (18185 / 1000000000000 : ℝ) (13878429826 / 1000000000000 : ℝ)
      (92075206593 / 1000000000000 : ℝ) (393460531394 / 1000000000000 : ℝ)) :
    paleyCliqueConst < ((64180 / 100000 : ℝ) : EReal) :=
  Quartet.cliqueBound_c64180_semicircle_of_edge_bounds
    Arithmetic.MellinBound.mellinUniformBound_unconditional
    Arithmetic.legendreHasseBound_proved hedge

/-- Unconditional Prokhorov extraction of a probability measure realizing `quartetFreeMoment` on
`[-quartetSignRadius, 35330 / 100000]` directly from pointwise moment convergence along primes
`p_n ≡ 1 (mod 4)` tending to infinity. -/
theorem exists_quartetFreeMoment_measure_of_tendsto_unconditional
    {p : ℕ → {q : ℕ // q.Prime ∧ q % 4 = 1}}
    (hp_top : Tendsto (fun n => (p n).val) atTop atTop)
    (hlim : ∀ j : ℕ, 1 ≤ j →
      Tendsto (fun n =>
        letI : Fact (p n).val.Prime := ⟨(p n).property.1⟩
        6 * (((Quartet.signOp (Quartet.qParamB : ℝ) 0 0 0 (p n).val) ^ j).trace /
          (Spectral.localSet (ZMod (p n).val)).card))
        atTop (𝓝 (QuartetFreeMoments.quartetFreeMoment j))) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
      (∀ᵐ x ∂μ, x ∈ Set.Icc (-QuartetFreeMoments.quartetSignRadius) (35330 / 100000)) ∧
      ∀ k : ℕ, ∫ x, x ^ k ∂μ = QuartetFreeMoments.quartetFreeMoment k :=
  QuartetFreeMoments.exists_quartetFreeMoment_measure_of_tendsto
    Arithmetic.MellinBound.mellinUniformBound_unconditional hp_top hlim

/-- Table 1 Row 5 (`0.68634297`) bound from doubly-logarithmic convergence of the finite-field
sign-subspace moments to `quartetFreeMoment` alone, with `MellinUniformBound` discharged
unconditionally. -/
theorem cliqueBound_c68634297_of_moment_conv
    (hconv : ∀ K' : ℝ, 0 < K' → ∃ C : ℝ, 0 < C ∧ ∃ A : ℝ, 0 < A ∧
      ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N ≤ p → p % 4 = 1 →
        ∀ j : ℕ, 1 ≤ j → (j : ℝ) ≤ K' * Real.log (Real.log p) →
          |6 * (((Quartet.signOp (Quartet.qParamB : ℝ) 0 0 0 p) ^ j).trace /
              (Spectral.localSet (ZMod p)).card) - QuartetFreeMoments.quartetFreeMoment j| ≤
            (p : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (C * (1 + (j : ℝ)) ^ A)) :
    paleyCliqueConst ≤ ((Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) : ℝ) : EReal) ∧
      Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) < (68634297 / 100000000 : ℝ) :=
  QuartetFreeMoments.cliqueBound_c68634297_of_mellin_and_moment_conv
    Arithmetic.MellinBound.mellinUniformBound_unconditional hconv

/-- Strict scalar corollary of `cliqueBound_c68634297_of_moment_conv`. -/
theorem paleyCliqueConst_lt_c68634297_of_moment_conv
    (hconv : ∀ K' : ℝ, 0 < K' → ∃ C : ℝ, 0 < C ∧ ∃ A : ℝ, 0 < A ∧
      ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N ≤ p → p % 4 = 1 →
        ∀ j : ℕ, 1 ≤ j → (j : ℝ) ≤ K' * Real.log (Real.log p) →
          |6 * (((Quartet.signOp (Quartet.qParamB : ℝ) 0 0 0 p) ^ j).trace /
              (Spectral.localSet (ZMod p)).card) - QuartetFreeMoments.quartetFreeMoment j| ≤
            (p : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (C * (1 + (j : ℝ)) ^ A)) :
    paleyCliqueConst < ((68634297 / 100000000 : ℝ) : EReal) :=
  QuartetFreeMoments.paleyCliqueConst_lt_c68634297_of_mellin_and_moment_conv
    Arithmetic.MellinBound.mellinUniformBound_unconditional hconv

/-- Table 1 Row 5 (`0.68634297`) bound from doubly-logarithmic moment convergence of
`cleanSignOp (ZMod p) qParamB` alone, with `MellinUniformBound` discharged unconditionally. -/
theorem paleyCliqueConst_lt_c68634297_of_cleanSignOp_conv
    (hconv : ∀ K' : ℝ, 0 < K' → ∃ C : ℝ, 0 < C ∧ ∃ A : ℝ, 0 < A ∧
      ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N ≤ p → p % 4 = 1 →
        ∀ j : ℕ, 1 ≤ j → (j : ℝ) ≤ K' * Real.log (Real.log p) →
          |6 * (((QuartetWordExpansion.cleanSignOp (ZMod p) (Quartet.qParamB : ℝ)) ^ j).trace /
              (Spectral.localSet (ZMod p)).card) - QuartetFreeMoments.quartetFreeMoment j| ≤
            (p : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (C * (1 + (j : ℝ)) ^ A)) :
    paleyCliqueConst < ((68634297 / 100000000 : ℝ) : EReal) :=
  QuartetWordExpansion.paleyCliqueConst_lt_c68634297_of_cleanSignOp_conv
    Arithmetic.MellinBound.mellinUniformBound_unconditional hconv

/-- Table 1 Row 5 (`0.68634297`) bound from fixed-`B`-count slice convergence alone, with
`MellinUniformBound` discharged unconditionally. -/
theorem paleyCliqueConst_lt_c68634297_of_bCount_conv
    (hslice : ∀ K' : ℝ, 0 < K' → ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ A₀ : ℝ, 0 < A₀ ∧
      ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N ≤ p → p % 4 = 1 →
        ∀ j : ℕ, 1 ≤ j → (j : ℝ) ≤ K' * Real.log (Real.log p) →
          ∀ n ∈ Finset.range (j + 1),
            |(∑ w ∈ QuartetWordExpansion.wordsWithBCount j n,
                6 * ((QuartetWordExpansion.wordProd
                  (QuartetWordExpansion.cleanQuartetA (ZMod p) (Quartet.qParamB : ℝ))
                  (QuartetWordExpansion.cleanQuartetB (ZMod p) (Quartet.qParamB : ℝ))
                  (List.ofFn w)).trace /
                  (Spectral.localSet (ZMod p)).card)) -
              6 * quartetSymTrace
                (QuartetFreeMoments.ncWordExcess (avgCumulant β₆) (baseEmbed M₆).toLinearMap
                  (M₆).E.toLinearMap (QuartetFreeMoments.cornerPow M₆) n (j - n))| ≤
              (p : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (C₀ * (1 + (j : ℝ)) ^ A₀)) :
    paleyCliqueConst < ((68634297 / 100000000 : ℝ) : EReal) :=
  QuartetWordExpansion.paleyCliqueConst_lt_c68634297_of_mellin_and_bCount_conv
    Arithmetic.MellinBound.mellinUniformBound_unconditional hslice

/-- Table 1 Row 5 (`0.68634297`) bound from uniform word-level convergence alone, with
`MellinUniformBound` discharged unconditionally. -/
theorem paleyCliqueConst_lt_c68634297_of_word_conv
    (W : ∀ j : ℕ, (Fin j → Bool) → ℝ)
    (hsum : ∀ j : ℕ, 1 ≤ j →
      ∑ w : Fin j → Bool, W j w = QuartetFreeMoments.quartetFreeMoment j)
    (hword : ∀ K' : ℝ, 0 < K' → ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ A₀ : ℝ, 0 < A₀ ∧
      ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N ≤ p → p % 4 = 1 →
        ∀ j : ℕ, 1 ≤ j → (j : ℝ) ≤ K' * Real.log (Real.log p) →
          ∀ w : Fin j → Bool,
            |6 * ((QuartetWordExpansion.wordProd
                (QuartetWordExpansion.cleanQuartetA (ZMod p) (Quartet.qParamB : ℝ))
                (QuartetWordExpansion.cleanQuartetB (ZMod p) (Quartet.qParamB : ℝ))
                (List.ofFn w)).trace /
                (Spectral.localSet (ZMod p)).card) - W j w| ≤
              (p : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (C₀ * (1 + (j : ℝ)) ^ A₀)) :
    paleyCliqueConst < ((68634297 / 100000000 : ℝ) : EReal) :=
  QuartetWordExpansion.paleyCliqueConst_lt_c68634297_of_mellin_and_word_conv
    Arithmetic.MellinBound.mellinUniformBound_unconditional W hsum hword

/-- Table 1 Row 12 (`5 / 8`) upper bound from quartet mean-square and two-copy energy hypotheses
on `5 / 8` prime clique sequences (re-exported from `TwoCopiesRowLimitBridge`, which is already
completely free of any Mellin hypothesis). -/
theorem paleyCliqueConst_lt_fiveEighths_of_quartet_and_energy
    (h : ∀ seq : FiveFaceCliqueBridge.PrimeCliqueSeq,
      StrictMono seq.p →
      Tendsto seq.p atTop atTop →
      Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop (𝓝 (5 / 8)) →
      Tendsto (fun k =>
        have : Fact (seq.p k).Prime := seq.prime k
        max (Higher.quartetMeanSq (seq.S k) - 4) 0) atTop (𝓝 0) ∧
      Tendsto (fun k =>
        have : Fact (seq.p k).Prime := seq.prime k
        max (TwoCopiesRowLimitBridge.finiteInteriorEnergy (seq.S k) +
          TwoCopiesRowLimitBridge.finiteExteriorEnergy (seq.S k)) 0)
          atTop (𝓝 0)) :
    paleyCliqueConst < ((5 / 8 : ℝ) : EReal) :=
  TwoCopiesRowLimitBridge.paleyCliqueConst_lt_fiveEighths_of_quartet_and_energy h

/-- Table 1 Row 7 (`0.66605`) bound from asymptotic `stageBoca` dilated shifted-moment bounds
alone, with `Higher.NontrivialMellinBound` discharged unconditionally. -/
theorem cliqueBound_c66605_of_boca_unconditional
    {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A]
    {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]
    (ρ : A →⋆ₐ[ℝ] (D →L[ℝ] D)) (v : D) (hv_norm : ‖v‖ = 1)
    {a b : A} (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b)
    (B : ∀ (p : ℕ) [Fact p.Prime], p % 4 = 1 →
      (CliqueBocaFrameBridge.LocalH p →L[ℝ] CliqueBocaFrameBridge.LocalH p))
    (hB_sa : ∀ (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1), IsSelfAdjoint (B p hp4))
    (hB_norm : ∀ (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1), ‖B p hp4‖ ≤ 2)
    (π : ∀ (p : ℕ) [Fact p.Prime], p % 4 = 1 →
      (A →⋆ₐ[ℝ] (CliqueBocaFrameBridge.LocalH p →L[ℝ] CliqueBocaFrameBridge.LocalH p)))
    {R : ℝ}
    (hπb : ∀ (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1), ‖π p hp4 b‖ ≤ R)
    (hsign : ∀ (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1),
      coords (Spectral.localSet (ZMod p)).card
          (CliqueBocaFrameBridge.bilinearOp (π p hp4) (B p hp4) a b) =
        CliqueBocaFrameBridge.reindexLocal p (CliqueBocaFrameBridge.row7SignOp p))
    {M e : ℝ} {e_seq : ℕ → ℝ}
    (he_lim : Tendsto e_seq atTop (𝓝 e))
    (he_lt : e < 393460531394 / 1000000000000)
    (hMe : 0 < M + e)
    (hlow : ∀ (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1) (i : Spectral.localSet (ZMod p)),
      -M ≤ (CliqueBocaFrameBridge.row7SignOp_isHermitian hp4).eigenvalues i)
    (hstage : ∀ᶠ m : ℕ in atTop, ∃ C : ℝ, 0 < C ∧
      (∀ (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1),
        ((M + 2 * R * (6 / ((m + 1 : ℝ) * Tree.Degree8.scale))) •
            (1 : CliqueDilationBridge.stageBocaH m (CliqueBocaFrameBridge.LocalH p)
                ρ v hv_norm →L[ℝ]
              CliqueDilationBridge.stageBocaH m (CliqueBocaFrameBridge.LocalH p) ρ v hv_norm) +
          CliqueBocaFrameBridge.stageBocaBilinearOp m (hB_sa p hp4) (hB_norm p hp4) (π p hp4)
            ρ v hv_norm a b).IsPositive) ∧
      (∀ K : ℝ, 0 < K → ∃ N : ℕ,
        ∀ (p : ℕ) [Fact p.Prime], N ≤ p → ∀ (hp4 : p % 4 = 1),
          let k := ⌈K * Real.log (Real.log p)⌉₊
          Tree.Frame.τ ((CliqueDilationBridge.stageBocaUCP m (π p hp4) ρ v hv_norm).matrix
              (((M + 2 * R * (6 / ((m + 1 : ℝ) * Tree.Degree8.scale))) •
                  (1 : CliqueDilationBridge.stageBocaH m (CliqueBocaFrameBridge.LocalH p)
                      ρ v hv_norm →L[ℝ]
                    CliqueDilationBridge.stageBocaH m (CliqueBocaFrameBridge.LocalH p)
                      ρ v hv_norm) +
                CliqueBocaFrameBridge.stageBocaBilinearOp m (hB_sa p hp4) (hB_norm p hp4)
                  (π p hp4) ρ v hv_norm a b) ^ k)) ≤
            (M + (e_seq m + 2 * R * (6 / ((m + 1 : ℝ) * Tree.Degree8.scale)))) ^ k +
              C ^ k / Real.sqrt p)) :
    paleyCliqueConst < ((66605 / 100000 : ℝ) : EReal) :=
  CliqueBocaFrameBridge.row7_bound_of_boca_dilated_moments
    nontrivialMellinBound_unconditional ρ v hv_norm ha hb B hB_sa hB_norm π hπb hsign
    he_lim he_lt hMe hlow hstage

/-- Full-margin Row 7 (`0.66605`) Boca-dilation bound for any limiting edge
`e < row7ForcingValue`, with `Higher.NontrivialMellinBound` discharged unconditionally. -/
theorem cliqueBound_c66605_of_boca_lt_forcing_unconditional
    {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A]
    {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]
    (ρ : A →⋆ₐ[ℝ] (D →L[ℝ] D)) (v : D) (hv_norm : ‖v‖ = 1)
    {a b : A} (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b)
    (B : ∀ (p : ℕ) [Fact p.Prime], p % 4 = 1 →
      (CliqueBocaFrameBridge.LocalH p →L[ℝ] CliqueBocaFrameBridge.LocalH p))
    (hB_sa : ∀ (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1), IsSelfAdjoint (B p hp4))
    (hB_norm : ∀ (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1), ‖B p hp4‖ ≤ 2)
    (π : ∀ (p : ℕ) [Fact p.Prime], p % 4 = 1 →
      (A →⋆ₐ[ℝ] (CliqueBocaFrameBridge.LocalH p →L[ℝ] CliqueBocaFrameBridge.LocalH p)))
    {R : ℝ}
    (hπb : ∀ (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1), ‖π p hp4 b‖ ≤ R)
    (hsign : ∀ (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1),
      coords (Spectral.localSet (ZMod p)).card
          (CliqueBocaFrameBridge.bilinearOp (π p hp4) (B p hp4) a b) =
        CliqueBocaFrameBridge.reindexLocal p (CliqueBocaFrameBridge.row7SignOp p))
    {M e : ℝ} {e_seq : ℕ → ℝ}
    (he_lim : Tendsto e_seq atTop (𝓝 e))
    (he_lt : e < CliqueDilationBridge.row7ForcingValue)
    (hMe : 0 < M + e)
    (hlow : ∀ (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1) (i : Spectral.localSet (ZMod p)),
      -M ≤ (CliqueBocaFrameBridge.row7SignOp_isHermitian hp4).eigenvalues i)
    (hstage : ∀ᶠ m : ℕ in atTop, ∃ C : ℝ, 0 < C ∧
      (∀ (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1),
        ((M + 2 * R * (6 / ((m + 1 : ℝ) * Tree.Degree8.scale))) •
            (1 : CliqueDilationBridge.stageBocaH m (CliqueBocaFrameBridge.LocalH p)
                ρ v hv_norm →L[ℝ]
              CliqueDilationBridge.stageBocaH m (CliqueBocaFrameBridge.LocalH p) ρ v hv_norm) +
          CliqueBocaFrameBridge.stageBocaBilinearOp m (hB_sa p hp4) (hB_norm p hp4) (π p hp4)
            ρ v hv_norm a b).IsPositive) ∧
      (∀ K : ℝ, 0 < K → ∃ N : ℕ,
        ∀ (p : ℕ) [Fact p.Prime], N ≤ p → ∀ (hp4 : p % 4 = 1),
          let k := ⌈K * Real.log (Real.log p)⌉₊
          Tree.Frame.τ ((CliqueDilationBridge.stageBocaUCP m (π p hp4) ρ v hv_norm).matrix
              (((M + 2 * R * (6 / ((m + 1 : ℝ) * Tree.Degree8.scale))) •
                  (1 : CliqueDilationBridge.stageBocaH m (CliqueBocaFrameBridge.LocalH p)
                      ρ v hv_norm →L[ℝ]
                    CliqueDilationBridge.stageBocaH m (CliqueBocaFrameBridge.LocalH p)
                      ρ v hv_norm) +
                CliqueBocaFrameBridge.stageBocaBilinearOp m (hB_sa p hp4) (hB_norm p hp4)
                  (π p hp4) ρ v hv_norm a b) ^ k)) ≤
            (M + (e_seq m + 2 * R * (6 / ((m + 1 : ℝ) * Tree.Degree8.scale)))) ^ k +
              C ^ k / Real.sqrt p)) :
    paleyCliqueConst < ((66605 / 100000 : ℝ) : EReal) :=
  CliqueBocaFrameBridge.row7_bound_of_boca_dilated_moments_of_lt_forcing
    nontrivialMellinBound_unconditional ρ v hv_norm ha hb B hB_sa hB_norm π hπb hsign
    he_lim he_lt hMe hlow hstage

/-- Unconditional Row 7 (`0.66605`) bound directly from one-sided shifted-moment bounds on
`row7SignOp`. -/
theorem dilation_bound_of_shifted_moments_unconditional
    {M e C : ℝ} (hMe : 0 < M + e) (hC : 0 < C)
    (he : e ≤ 393460531394 / 1000000000000)
    (hlow : ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (i : Spectral.localSet (ZMod p)),
      -M ≤ (Quartet.signOp_isHermitian (b := 608788268242 / 1000000000000)
        (lam := 18185 / 1000000000000)
        (gam := (13878429826 / 1000000000000) / (1497 / 1000))
        (eta := (92075206593 / 1000000000000) / (1497 / 1000)) hp).eigenvalues i)
    (hupper : ∀ K : ℝ, 0 < K → ∃ N : ℕ,
      ∀ (p : ℕ) [Fact p.Prime], N ≤ p → p % 4 = 1 →
        let k := ⌈K * Real.log (Real.log p)⌉₊
        ((M • 1 + Quartet.signOp (608788268242 / 1000000000000) (18185 / 1000000000000)
          ((13878429826 / 1000000000000) / (1497 / 1000))
          ((92075206593 / 1000000000000) / (1497 / 1000)) p) ^ k).trace /
            (Spectral.localSet (ZMod p)).card ≤
          (M + e) ^ k + C ^ k / Real.sqrt p) :
    paleyCliqueConst < ((66605 / 100000 : ℝ) : EReal) :=
  Quartet.dilation_bound_of_shifted_moments
    Arithmetic.MellinBound.mellinUniformBound_unconditional hMe hC he hlow hupper

end UnconditionalMellinBridges

/-! ## Section 2: Unconditional first-moment (`j = 1`) calibration -/

section FirstMomentCalibration

private lemma one_div_prime_le_one_div_sqrt (p : ℕ) [Fact p.Prime] :
    (1 : ℝ) / (p : ℝ) ≤ 1 / Real.sqrt (p : ℝ) := by
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hs_pos : (0 : ℝ) < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
  have hs_ge1 : (1 : ℝ) ≤ Real.sqrt (p : ℝ) := Real.le_sqrt_of_sq_le (by linarith)
  have hsq : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = (p : ℝ) := Real.mul_self_sqrt hp_pos.le
  have hs_le : Real.sqrt (p : ℝ) ≤ (p : ℝ) := by nlinarith
  exact one_div_le_one_div_of_le hs_pos hs_le

/-- For every `j ≥ 1`, `(cleanSignOp K b) ^ j` collapses to a single leading `signProj` times the
`j`-th power of the uncompressed sum `rawQuartetA K b + rawQuartetB K b`. -/
theorem cleanSignOp_pow_eq_signProj_mul {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) (b : ℝ) {j : ℕ} (hj : 1 ≤ j) :
    QuartetWordExpansion.cleanSignOp K b ^ j =
      Quartet.signProj K *
        (QuartetWordExpansion.rawQuartetA K b + QuartetWordExpansion.rawQuartetB K b) ^ j := by
  let P := Quartet.signProj K
  let R := QuartetWordExpansion.rawQuartetA K b + QuartetWordExpansion.rawQuartetB K b
  have hclean : QuartetWordExpansion.cleanSignOp K b = P * R := by
    rw [QuartetWordExpansion.cleanSignOp,
      QuartetWordExpansion.cleanQuartetA_eq_signProj_mul_raw hq,
      QuartetWordExpansion.cleanQuartetB_eq_signProj_mul_raw hq, ← Matrix.mul_add]
  have hcomm : P * R = R * P := by
    dsimp only [P, R]
    rw [Matrix.mul_add, Matrix.add_mul, QuartetWordExpansion.commute_signProj_rawQuartetA hq b,
      QuartetWordExpansion.commute_signProj_rawQuartetB hq b]
  have hcomm_pow : ∀ m : ℕ, P * R ^ m = R ^ m * P := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc]
  have hP2 : P * P = P := Quartet.signProj_mul_self hq
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  clear hj
  rw [Nat.add_comm 1 k]
  induction k with
  | zero => simpa [P, R] using hclean
  | succ k ih =>
    calc QuartetWordExpansion.cleanSignOp K b ^ (k + 1 + 1)
        = (P * R ^ (k + 1)) * (P * R) := by rw [pow_succ, ih, hclean]
      _ = P * ((R ^ (k + 1) * P) * R) := by simp only [Matrix.mul_assoc]
      _ = P * ((P * R ^ (k + 1)) * R) := by rw [← hcomm_pow (k + 1)]
      _ = (P * P) * (R ^ (k + 1) * R) := by simp only [Matrix.mul_assoc]
      _ = P * R ^ (k + 1 + 1) := by rw [hP2, ← pow_succ]

/-- Twisted-trace decomposition of `6 * ((cleanSignOp K b) ^ j).trace` for every `j ≥ 1`. -/
theorem six_mul_cleanSignOp_pow_trace_eq {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) (b : ℝ) {j : ℕ} (hj : 1 ≤ j) :
    6 * (QuartetWordExpansion.cleanSignOp K b ^ j).trace =
      ((QuartetWordExpansion.rawQuartetA K b + QuartetWordExpansion.rawQuartetB K b) ^ j).trace +
        ∑ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin 3))).erase 1,
          ((Equiv.Perm.sign π : ℤ) : ℝ) *
            (Quartet.permMat K π *
              (QuartetWordExpansion.rawQuartetA K b +
                QuartetWordExpansion.rawQuartetB K b) ^ j).trace := by
  rw [cleanSignOp_pow_eq_signProj_mul hq b hj, signProj_trace_cancel]
  ring

/-- Left multiplication by `permMat K π` shifts the row index by `permLocal hq π⁻¹`. -/
theorem permMat_mul_apply_eq {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) (π : Equiv.Perm (Fin 3))
    (W : Matrix (Spectral.localSet K) (Spectral.localSet K) ℝ)
    (x y : Spectral.localSet K) :
    (Quartet.permMat K π * W) x y = W (Quartet.permLocal hq π⁻¹ x) y := by
  simp only [Matrix.mul_apply, Quartet.permMat, Matrix.of_apply]
  rw [Finset.sum_eq_single (Quartet.permLocal hq π⁻¹ x)]
  · have hact : Spectral.pgl2Act (Quartet.permPGL π)
        (some (Quartet.permLocal hq π⁻¹ x).val) = some x.val := by
      rw [← Quartet.permLocal_spec hq π⁻¹ x, ← Spectral.pgl2Act_mul, ← Quartet.permPGL_mul,
        mul_inv_cancel, Quartet.permPGL_one, Spectral.pgl2Act_one]
    simp [hact]
  · intro z _ hzne
    have hne : Spectral.pgl2Act (Quartet.permPGL π) (some z.val) ≠ some x.val := by
      intro h
      apply hzne
      have h1 : Spectral.pgl2Act (Quartet.permPGL π⁻¹) (some x.val) = some z.val := by
        rw [← h, ← Spectral.pgl2Act_mul, ← Quartet.permPGL_mul, inv_mul_cancel,
          Quartet.permPGL_one, Spectral.pgl2Act_one]
      exact Subtype.ext (Option.some_injective _
        (h1.symm.trans (Quartet.permLocal_spec hq π⁻¹ x)))
    simp [hne]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Any uniform entrywise bound `|W x y| ≤ B` yields `|(permMat K π * W).trace| ≤ |D| * B`. -/
theorem abs_trace_permMat_mul_le_of_entry_le {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) (π : Equiv.Perm (Fin 3))
    {W : Matrix (Spectral.localSet K) (Spectral.localSet K) ℝ} {B : ℝ}
    (hB : ∀ x y, |W x y| ≤ B) :
    |(Quartet.permMat K π * W).trace| ≤ ((Spectral.localSet K).card : ℝ) * B := by
  rw [Matrix.trace]
  calc |∑ x : Spectral.localSet K, (Quartet.permMat K π * W).diag x|
      ≤ ∑ x : Spectral.localSet K, |(Quartet.permMat K π * W).diag x| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x : Spectral.localSet K, |W (Quartet.permLocal hq π⁻¹ x) x| :=
        Finset.sum_congr rfl fun x _ => by rw [Matrix.diag_apply, permMat_mul_apply_eq hq]
    _ ≤ ∑ _x : Spectral.localSet K, B := Finset.sum_le_sum fun _ _ => hB _ _
    _ = ((Spectral.localSet K).card : ℝ) * B := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]

/-- The unsigned pair operator `opB0 K` has zero trace. -/
theorem trace_opB0_eq_zero {K : Type*} [Field K] [Fintype K] [DecidableEq K] :
    (Quartet.opB0 K).trace = 0 := by
  simp [Matrix.trace, Quartet.opB0]

/-- The signed pair operator `opB1 K` has zero trace. -/
theorem trace_opB1_eq_zero {K : Type*} [Field K] [Fintype K] [DecidableEq K] :
    (Quartet.opB1 K).trace = 0 := by
  simp [Matrix.trace, Quartet.opB1, Quartet.opB0]

/-- The uncompressed signed-pair letter `rawQuartetB K b` has zero trace. -/
theorem trace_rawQuartetB_eq_zero {K : Type*} [Field K] [Fintype K] [DecidableEq K] (b : ℝ) :
    (QuartetWordExpansion.rawQuartetB K b).trace = 0 := by
  rw [QuartetWordExpansion.rawQuartetB, Matrix.trace_smul, trace_opB1_eq_zero, smul_zero]

/-- Exact constant diagonal of `localX K ^ 2 - (1 / 4) • 1` on `localSet K`:
every diagonal entry equals `-9 / (4 q)`. -/
theorem centered_localX_sq_diag_eq {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) (x : Spectral.localSet K) :
    (Spectral.localX K ^ 2 - (1 / 4 : ℝ) • 1 :
      Matrix (Spectral.localSet K) (Spectral.localSet K) ℝ) x x =
      -(9 / (4 * (Fintype.card K : ℝ))) := by
  have hdiff := congrArg (fun M : Matrix _ _ ℝ => M x x) (opB0_sub_centered_sq hq)
  rw [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
    Matrix.one_apply_eq, Matrix.of_apply, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at hdiff
  have hb0 : Quartet.opB0 K x x = 0 := by simp [Quartet.opB0]
  rw [hb0] at hdiff
  linarith [show 3 / (4 * (Fintype.card K : ℝ)) + 3 / (2 * (Fintype.card K : ℝ)) =
    9 / (4 * (Fintype.card K : ℝ)) by ring]

/-- Exact trace of `rawQuartetA K b`: `-(1 - b) * (9 / (4 q)) * |D|`. -/
theorem trace_rawQuartetA_eq {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) (b : ℝ) :
    (QuartetWordExpansion.rawQuartetA K b).trace =
      -(1 - b) * (9 / (4 * (Fintype.card K : ℝ))) * ((Spectral.localSet K).card : ℝ) := by
  rw [QuartetWordExpansion.rawQuartetA, Matrix.trace_smul, smul_eq_mul, Matrix.trace]
  simp only [Matrix.diag_apply, centered_localX_sq_diag_eq hq, Finset.sum_const, Finset.card_univ,
    Fintype.card_coe, nsmul_eq_mul]
  ring

/-- Unconditional pointwise Hasse bound on every entry of `opB0 (ZMod p)`:
`|opB0 (ZMod p) x y| ≤ 3 / (2 √p)`. -/
theorem abs_opB0_entry_le {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    (x y : Spectral.localSet (ZMod p)) :
    |Quartet.opB0 (ZMod p) x y| ≤ 3 / (2 * Real.sqrt (p : ℝ)) := by
  by_cases hxy : x = y
  · subst hxy
    simp only [Quartet.opB0, Matrix.of_apply, ↓reduceIte, abs_zero]
    positivity
  · have hx := (Finset.mem_filter.mp x.property).2
    have hy := (Finset.mem_filter.mp y.property).2
    have hx0 : x.val ≠ 0 := fun h => by simp [h] at hx
    have hx1 : x.val ≠ 1 := fun h => by simp [h] at hx
    have hy0 : y.val ≠ 0 := fun h => by simp [h] at hy
    have hy1 : y.val ≠ 1 := fun h => by simp [h] at hy
    have hxy' : x.val ≠ y.val := fun h => hxy (Subtype.ext h)
    have h01 : (0 : ZMod p) ≠ 1 := zero_ne_one
    have hv1 : |Quartet.quartetV (ZMod p) none (some 0) (some x.val) (some y.val)| ≤ 2 :=
      TwoCopiesRowLimitBridge.abs_quartetV_le_two_of_distinct hp4
        (by simp) (by simp) (by simp [hx0.symm]) (by simp) (by simp [hy0.symm]) (by simp [hxy'])
    have hv2 : |Quartet.quartetV (ZMod p) none (some 1) (some x.val) (some y.val)| ≤ 2 :=
      TwoCopiesRowLimitBridge.abs_quartetV_le_two_of_distinct hp4
        (by simp) (by simp) (by simp [hx1.symm]) (by simp) (by simp [hy1.symm]) (by simp [hxy'])
    have hv3 : |Quartet.quartetV (ZMod p) (some 0) (some 1) (some x.val) (some y.val)| ≤ 2 :=
      TwoCopiesRowLimitBridge.abs_quartetV_le_two_of_distinct hp4
        (by simp [h01]) (by simp [hx0.symm]) (by simp [hx1.symm])
        (by simp [hy0.symm]) (by simp [hy1.symm]) (by simp [hxy'])
    simp only [Quartet.opB0, Matrix.of_apply, hxy, ↓reduceIte, ZMod.card, abs_mul]
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (4 * Real.sqrt (p : ℝ)))]
    have hsum :
        |Quartet.quartetV (ZMod p) none (some 0) (some x.val) (some y.val) +
          Quartet.quartetV (ZMod p) none (some 1) (some x.val) (some y.val) +
          Quartet.quartetV (ZMod p) (some 0) (some 1) (some x.val) (some y.val)| ≤ 6 := by
      have h12 := abs_add_le
        (Quartet.quartetV (ZMod p) none (some 0) (some x.val) (some y.val))
        (Quartet.quartetV (ZMod p) none (some 1) (some x.val) (some y.val))
      have h123 := abs_add_le
        (Quartet.quartetV (ZMod p) none (some 0) (some x.val) (some y.val) +
          Quartet.quartetV (ZMod p) none (some 1) (some x.val) (some y.val))
        (Quartet.quartetV (ZMod p) (some 0) (some 1) (some x.val) (some y.val))
      linarith
    exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans (le_of_eq (by ring))

/-- Unconditional pointwise Hasse bound on every entry of `opB1 (ZMod p)`:
`|opB1 (ZMod p) x y| ≤ 3 / (2 √p)`. -/
theorem abs_opB1_entry_le {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    (x y : Spectral.localSet (ZMod p)) :
    |Quartet.opB1 (ZMod p) x y| ≤ 3 / (2 * Real.sqrt (p : ℝ)) := by
  have hq : Fintype.card (ZMod p) % 4 = 1 := by simpa [ZMod.card] using hp4
  simp only [Quartet.opB1, Matrix.of_apply, abs_mul]
  have hc : |Spectral.projConfR (ZMod p) (some x.val) (some y.val)| ≤ 1 := by
    by_cases hxy : x = y
    · subst hxy
      simp [Spectral.projConfR_diag hq]
    · have hne : (some x.val : Option (ZMod p)) ≠ some y.val :=
        fun h => hxy (Subtype.ext (Option.some_injective _ h))
      rcases sq_eq_one_iff.mp (Spectral.projConfR_sq_eq_one_of_ne hq hne) with h | h <;> simp [h]
  calc |Spectral.projConfR (ZMod p) (some x.val) (some y.val)| * |Quartet.opB0 (ZMod p) x y|
      ≤ 1 * (3 / (2 * Real.sqrt (p : ℝ))) :=
        mul_le_mul hc (abs_opB0_entry_le hp4 x y) (abs_nonneg _) zero_le_one
    _ = 3 / (2 * Real.sqrt (p : ℝ)) := one_mul _

/-- Unconditional pointwise entry bound on `localX (ZMod p) ^ 2 - (1 / 4) • 1`:
every entry has absolute value at most `15 / (4 √p)`. -/
theorem abs_centered_localX_sq_entry_le {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    (x y : Spectral.localSet (ZMod p)) :
    |(Spectral.localX (ZMod p) ^ 2 - (1 / 4 : ℝ) • 1 :
        Matrix (Spectral.localSet (ZMod p)) (Spectral.localSet (ZMod p)) ℝ) x y| ≤
      15 / (4 * Real.sqrt (p : ℝ)) := by
  have hq : Fintype.card (ZMod p) % 4 = 1 := by simpa [ZMod.card] using hp4
  have hinv_le := one_div_prime_le_one_div_sqrt p
  have hdiff := congrArg (fun M : Matrix _ _ ℝ => M x y) (opB0_sub_centered_sq hq)
  rw [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.of_apply, smul_eq_mul, smul_eq_mul, mul_one, ZMod.card] at hdiff
  have hentry :
      (Spectral.localX (ZMod p) ^ 2 - (1 / 4 : ℝ) • 1 :
          Matrix (Spectral.localSet (ZMod p)) (Spectral.localSet (ZMod p)) ℝ) x y =
        Quartet.opB0 (ZMod p) x y -
          ((3 / (4 * (p : ℝ))) * (if x = y then (1 : ℝ) else 0) + 3 / (2 * (p : ℝ))) := by
    linarith
  rw [hentry]
  have htri :
      |Quartet.opB0 (ZMod p) x y -
          ((3 / (4 * (p : ℝ))) * (if x = y then (1 : ℝ) else 0) + 3 / (2 * (p : ℝ)))| ≤
        |Quartet.opB0 (ZMod p) x y| +
          |(3 / (4 * (p : ℝ))) * (if x = y then (1 : ℝ) else 0) + 3 / (2 * (p : ℝ))| :=
    abs_sub _ _
  have herr_nn :
      0 ≤ (3 / (4 * (p : ℝ))) * (if x = y then (1 : ℝ) else 0) + 3 / (2 * (p : ℝ)) := by
    split_ifs <;> positivity
  have herr_le :
      (3 / (4 * (p : ℝ))) * (if x = y then (1 : ℝ) else 0) + 3 / (2 * (p : ℝ)) ≤
        9 / (4 * (p : ℝ)) := by
    split_ifs
    · linarith [show (3 / (4 * (p : ℝ))) * 1 + 3 / (2 * (p : ℝ)) = 9 / (4 * (p : ℝ)) by ring]
    · have : 0 ≤ 3 / (4 * (p : ℝ)) := by positivity
      linarith [show 3 / (2 * (p : ℝ)) + 3 / (4 * (p : ℝ)) = 9 / (4 * (p : ℝ)) by ring]
  have h94 : 9 / (4 * (p : ℝ)) ≤ 9 / (4 * Real.sqrt (p : ℝ)) := by
    calc 9 / (4 * (p : ℝ)) = (9 / 4) * (1 / (p : ℝ)) := by ring
      _ ≤ (9 / 4) * (1 / Real.sqrt (p : ℝ)) := mul_le_mul_of_nonneg_left hinv_le (by norm_num)
      _ = 9 / (4 * Real.sqrt (p : ℝ)) := by ring
  rw [abs_of_nonneg herr_nn] at htri
  have hb0 := abs_opB0_entry_le hp4 x y
  have hsum : 3 / (2 * Real.sqrt (p : ℝ)) + 9 / (4 * Real.sqrt (p : ℝ)) =
      15 / (4 * Real.sqrt (p : ℝ)) := by ring
  linarith

/-- Unconditional `O(1 / √p)` first-moment bound for `cleanQuartetA (ZMod p) b`. -/
theorem cleanQuartetA_trace_bound (b : ℝ) (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1) :
    |6 * ((QuartetWordExpansion.cleanQuartetA (ZMod p) b).trace /
        (Spectral.localSet (ZMod p)).card)| ≤
      21 * |1 - b| / Real.sqrt (p : ℝ) := by
  rcases Nat.eq_zero_or_pos (Spectral.localSet (ZMod p)).card with hD0 | hDpos
  · simp only [hD0, Nat.cast_zero, div_zero, mul_zero, abs_zero]
    positivity
  · have hD_posR : (0 : ℝ) < ((Spectral.localSet (ZMod p)).card : ℝ) := by exact_mod_cast hDpos
    have hq : Fintype.card (ZMod p) % 4 = 1 := by simpa [ZMod.card] using hp4
    have hinv_le := one_div_prime_le_one_div_sqrt p
    have htw : ∀ π : Equiv.Perm (Fin 3), π ≠ 1 →
        |(Quartet.permMat (ZMod p) π * QuartetWordExpansion.rawQuartetA (ZMod p) b).trace /
            (Spectral.localSet (ZMod p)).card| ≤
          |1 - b| * (15 / (4 * Real.sqrt (p : ℝ))) := by
      intro π _
      have hentry : ∀ x y : Spectral.localSet (ZMod p),
          |QuartetWordExpansion.rawQuartetA (ZMod p) b x y| ≤
            |1 - b| * (15 / (4 * Real.sqrt (p : ℝ))) := fun x y => by
        rw [QuartetWordExpansion.rawQuartetA, Matrix.smul_apply, smul_eq_mul, abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_centered_localX_sq_entry_le hp4 x y) (abs_nonneg _)
      rw [abs_div, abs_of_pos hD_posR, div_le_iff₀ hD_posR, mul_comm]
      exact abs_trace_permMat_mul_le_of_entry_le hq π hentry
    have herr := signProj_trace_error (QuartetWordExpansion.rawQuartetA (ZMod p) b) htw
    rw [← QuartetWordExpansion.cleanQuartetA_eq_signProj_mul_raw hq b] at herr
    have herr6 :
        |6 * ((QuartetWordExpansion.cleanQuartetA (ZMod p) b).trace /
              (Spectral.localSet (ZMod p)).card) -
            (QuartetWordExpansion.rawQuartetA (ZMod p) b).trace /
              (Spectral.localSet (ZMod p)).card| ≤
          5 * (|1 - b| * (15 / (4 * Real.sqrt (p : ℝ)))) := by
      have hmul := mul_le_mul_of_nonneg_left herr (by norm_num : (0 : ℝ) ≤ 6)
      have h6 : 6 * |(QuartetWordExpansion.cleanQuartetA (ZMod p) b).trace /
            (Spectral.localSet (ZMod p)).card -
          1 / 6 * ((QuartetWordExpansion.rawQuartetA (ZMod p) b).trace /
            (Spectral.localSet (ZMod p)).card)| =
          |6 * ((QuartetWordExpansion.cleanQuartetA (ZMod p) b).trace /
              (Spectral.localSet (ZMod p)).card) -
            (QuartetWordExpansion.rawQuartetA (ZMod p) b).trace /
              (Spectral.localSet (ZMod p)).card| := by
        rw [← abs_of_pos (by norm_num : (0 : ℝ) < 6), ← abs_mul]
        congr 1
        ring
      rw [h6] at hmul
      exact hmul.trans (le_of_eq (by ring))
    have hraw :
        |(QuartetWordExpansion.rawQuartetA (ZMod p) b).trace /
            (Spectral.localSet (ZMod p)).card| ≤
          |1 - b| * (9 / (4 * Real.sqrt (p : ℝ))) := by
      rw [trace_rawQuartetA_eq hq b, ZMod.card, mul_div_cancel_right₀ _ hD_posR.ne',
        abs_mul, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 9 / (4 * (p : ℝ)))]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      calc 9 / (4 * (p : ℝ)) = (9 / 4) * (1 / (p : ℝ)) := by ring
        _ ≤ (9 / 4) * (1 / Real.sqrt (p : ℝ)) := mul_le_mul_of_nonneg_left hinv_le (by norm_num)
        _ = 9 / (4 * Real.sqrt (p : ℝ)) := by ring
    have htri := abs_sub_le
      (6 * ((QuartetWordExpansion.cleanQuartetA (ZMod p) b).trace /
        (Spectral.localSet (ZMod p)).card))
      ((QuartetWordExpansion.rawQuartetA (ZMod p) b).trace /
        (Spectral.localSet (ZMod p)).card) 0
    simp only [sub_zero] at htri
    have hsum :
        5 * (|1 - b| * (15 / (4 * Real.sqrt (p : ℝ)))) +
          |1 - b| * (9 / (4 * Real.sqrt (p : ℝ))) = 21 * |1 - b| / Real.sqrt (p : ℝ) := by ring
    linarith

/-- Unconditional `O(1 / √p)` first-moment bound for `cleanQuartetB (ZMod p) b`. -/
theorem cleanQuartetB_trace_bound (b : ℝ) (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1) :
    |6 * ((QuartetWordExpansion.cleanQuartetB (ZMod p) b).trace /
        (Spectral.localSet (ZMod p)).card)| ≤
      (15 / 2 : ℝ) * |b| / Real.sqrt (p : ℝ) := by
  rcases Nat.eq_zero_or_pos (Spectral.localSet (ZMod p)).card with hD0 | hDpos
  · simp only [hD0, Nat.cast_zero, div_zero, mul_zero, abs_zero]
    positivity
  · have hD_posR : (0 : ℝ) < ((Spectral.localSet (ZMod p)).card : ℝ) := by exact_mod_cast hDpos
    have hq : Fintype.card (ZMod p) % 4 = 1 := by simpa [ZMod.card] using hp4
    have htw : ∀ π : Equiv.Perm (Fin 3), π ≠ 1 →
        |(Quartet.permMat (ZMod p) π * QuartetWordExpansion.rawQuartetB (ZMod p) b).trace /
            (Spectral.localSet (ZMod p)).card| ≤
          |b| * (3 / (2 * Real.sqrt (p : ℝ))) := by
      intro π _
      have hentry : ∀ x y : Spectral.localSet (ZMod p),
          |QuartetWordExpansion.rawQuartetB (ZMod p) b x y| ≤
            |b| * (3 / (2 * Real.sqrt (p : ℝ))) := fun x y => by
        rw [QuartetWordExpansion.rawQuartetB, Matrix.smul_apply, smul_eq_mul, abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_opB1_entry_le hp4 x y) (abs_nonneg _)
      rw [abs_div, abs_of_pos hD_posR, div_le_iff₀ hD_posR, mul_comm]
      exact abs_trace_permMat_mul_le_of_entry_le hq π hentry
    have herr := signProj_trace_error (QuartetWordExpansion.rawQuartetB (ZMod p) b) htw
    rw [← QuartetWordExpansion.cleanQuartetB_eq_signProj_mul_raw hq b,
      trace_rawQuartetB_eq_zero, zero_div, mul_zero, sub_zero] at herr
    have hmul := mul_le_mul_of_nonneg_left herr (by norm_num : (0 : ℝ) ≤ 6)
    have h6 : 6 * |(QuartetWordExpansion.cleanQuartetB (ZMod p) b).trace /
          (Spectral.localSet (ZMod p)).card| =
        |6 * ((QuartetWordExpansion.cleanQuartetB (ZMod p) b).trace /
          (Spectral.localSet (ZMod p)).card)| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    rw [h6] at hmul
    exact hmul.trans (le_of_eq (by ring))

/-- Unconditional `O(1 / √p)` first-moment bound for `cleanSignOp (ZMod p) b`. -/
theorem cleanSignOp_trace_one_bound (b : ℝ) (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1) :
    |6 * (((QuartetWordExpansion.cleanSignOp (ZMod p) b) ^ 1).trace /
        (Spectral.localSet (ZMod p)).card) - 0| ≤
      (21 * |1 - b| + (15 / 2 : ℝ) * |b|) / Real.sqrt (p : ℝ) := by
  rw [sub_zero, pow_one, QuartetWordExpansion.cleanSignOp, Matrix.trace_add, add_div, mul_add]
  have htri := abs_add_le
    (6 * ((QuartetWordExpansion.cleanQuartetA (ZMod p) b).trace /
      (Spectral.localSet (ZMod p)).card))
    (6 * ((QuartetWordExpansion.cleanQuartetB (ZMod p) b).trace /
      (Spectral.localSet (ZMod p)).card))
  have hA := cleanQuartetA_trace_bound b p hp4
  have hB := cleanQuartetB_trace_bound b p hp4
  have hsum : 21 * |1 - b| / Real.sqrt (p : ℝ) + (15 / 2 : ℝ) * |b| / Real.sqrt (p : ℝ) =
      (21 * |1 - b| + (15 / 2 : ℝ) * |b|) / Real.sqrt (p : ℝ) := by ring
  linarith

/-- Unconditional `O(1 / √p)` first-moment bound for `Quartet.signOp b 0 0 0 p` for arbitrary
`b : ℝ`. -/
theorem signOp_trace_one_bound (b : ℝ) (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1) :
    |6 * (((Quartet.signOp b 0 0 0 p) ^ 1).trace / (Spectral.localSet (ZMod p)).card) - 0| ≤
      ((51 / 2 : ℝ) * |1 - b| + (15 / 2 : ℝ) * |b|) / Real.sqrt (p : ℝ) := by
  have hpert := QuartetWordExpansion.abs_signOp_trace_sub_cleanSignOp_trace_le
    Arithmetic.MellinBound.mellinUniformBound_unconditional b p hp4 1
  simp only [Nat.cast_one, Nat.sub_self, pow_zero, mul_one] at hpert
  have hpert_sqrt : (9 / 2 : ℝ) * |1 - b| / (p : ℝ) ≤
      (9 / 2 : ℝ) * |1 - b| / Real.sqrt (p : ℝ) := by
    calc (9 / 2 : ℝ) * |1 - b| / (p : ℝ)
        = (9 / 2 : ℝ) * |1 - b| * (1 / (p : ℝ)) := by ring
      _ ≤ (9 / 2 : ℝ) * |1 - b| * (1 / Real.sqrt (p : ℝ)) :=
          mul_le_mul_of_nonneg_left (one_div_prime_le_one_div_sqrt p) (by positivity)
      _ = (9 / 2 : ℝ) * |1 - b| / Real.sqrt (p : ℝ) := by ring
  have hclean := cleanSignOp_trace_one_bound b p hp4
  have htri := abs_sub_le
    (6 * (((Quartet.signOp b 0 0 0 p) ^ 1).trace / (Spectral.localSet (ZMod p)).card))
    (6 * (((QuartetWordExpansion.cleanSignOp (ZMod p) b) ^ 1).trace /
      (Spectral.localSet (ZMod p)).card)) 0
  have hsum :
      (9 / 2 : ℝ) * |1 - b| / Real.sqrt (p : ℝ) +
          (21 * |1 - b| + (15 / 2 : ℝ) * |b|) / Real.sqrt (p : ℝ) =
        ((51 / 2 : ℝ) * |1 - b| + (15 / 2 : ℝ) * |b|) / Real.sqrt (p : ℝ) := by ring
  linarith

/-- Unconditional explicit `16 / √p` first-moment calibration at the Row 5 quartet parameter
`qParamB`, proving the `j = 1` case of `hconv` with zero hypotheses. -/
theorem quartetSignOp_trace_one_bound (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1) :
    |6 * (((Quartet.signOp (Quartet.qParamB : ℝ) 0 0 0 p) ^ 1).trace /
        (Spectral.localSet (ZMod p)).card) - QuartetFreeMoments.quartetFreeMoment 1| ≤
      16 / Real.sqrt (p : ℝ) := by
  rw [QuartetWordExpansion.quartetFreeMoment_one]
  refine (signOp_trace_one_bound (Quartet.qParamB : ℝ) p hp4).trans ?_
  refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  simp only [Quartet.qParamB, Rat.cast_div, Rat.cast_ofNat]
  norm_num

/-- Unconditional first-moment convergence (`j = 1`) along any sequence of primes `p_n ≡ 1 (mod 4)`
tending to infinity. -/
theorem tendsto_quartetSignOp_trace_one
    {p : ℕ → {q : ℕ // q.Prime ∧ q % 4 = 1}}
    (hp_top : Tendsto (fun n => (p n).val) atTop atTop) :
    Tendsto (fun n =>
      letI : Fact (p n).val.Prime := ⟨(p n).property.1⟩
      6 * (((Quartet.signOp (Quartet.qParamB : ℝ) 0 0 0 (p n).val) ^ 1).trace /
        (Spectral.localSet (ZMod (p n).val)).card))
      atTop (𝓝 (QuartetFreeMoments.quartetFreeMoment 1)) := by
  have hsqrt_top : Tendsto (fun n => Real.sqrt ((p n).val : ℝ)) atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun B => ?_
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (hp_top.eventually (eventually_ge_atTop ⌈max B 0 ^ 2⌉₊))
    refine ⟨N, fun n hn => ?_⟩
    have hsq : max B 0 ^ 2 ≤ ((p n).val : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hN n hn)
    exact (le_max_left B 0).trans (Real.le_sqrt_of_sq_le hsq)
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
    ((tendsto_const_nhds (x := (16 : ℝ))).div_atTop hsqrt_top)
  let : Fact (p n).val.Prime := ⟨(p n).property.1⟩
  simpa only [Real.norm_eq_abs] using quartetSignOp_trace_one_bound (p n).val (p n).property.2

end FirstMomentCalibration

/-! ## Section 3: Exact finite-field second-moment (`j = 2`) identities and reductions -/

section SecondMomentIdentities

/-- For any real symmetric matrix `M`, `(M ^ 2).trace = ∑ x, ∑ y, (M x y) ^ 2`. -/
theorem trace_sq_eq_sum_sq_of_isSymm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsSymm) :
    (M ^ 2).trace = ∑ x : ι, ∑ y : ι, (M x y) ^ 2 := by
  simp only [pow_two, Matrix.trace, Matrix.diag, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  have hxy : M y x = M x y := by
    simpa only [Matrix.transpose_apply] using congrFun (congrFun hM.eq x) y
  rw [hxy]

/-- Exact finite-field second-moment identity: `((opB1 K) ^ 2).trace = ((opB0 K) ^ 2).trace`
identically over every finite field `K` with `|K| ≡ 1 (mod 4)`. -/
theorem trace_opB1_sq_eq_trace_opB0_sq {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) :
    (Quartet.opB1 K ^ 2).trace = (Quartet.opB0 K ^ 2).trace := by
  rw [trace_sq_eq_sum_sq_of_isSymm (Quartet.opB1_isSymm hq),
    trace_sq_eq_sum_sq_of_isSymm (Quartet.opB0_isSymm hq)]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases hxy : x = y
  · subst hxy
    simp [Quartet.opB1, Quartet.opB0]
  · have hne : (some x.val : Option K) ≠ some y.val :=
      fun h => hxy (Subtype.ext (Option.some_injective _ h))
    simp only [Quartet.opB1, Matrix.of_apply, mul_pow,
      Spectral.projConfR_sq_eq_one_of_ne hq hne, one_mul]

/-- Exact signed-Frobenius formula for the cross trace `(opB0 K * opB1 K).trace`. -/
theorem trace_opB0_mul_opB1_eq {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) :
    (Quartet.opB0 K * Quartet.opB1 K).trace =
      ∑ x : Spectral.localSet K, ∑ y : Spectral.localSet K,
        Spectral.projConfR K (some x.val) (some y.val) * (Quartet.opB0 K x y) ^ 2 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  have hsymm : Quartet.opB1 K y x = Quartet.opB1 K x y := by
    simpa only [Matrix.transpose_apply] using
      congrFun (congrFun (Quartet.opB1_isSymm hq).eq x) y
  rw [hsymm, Quartet.opB1, Matrix.of_apply]
  ring

private lemma trace_allOnes_mul_eq_dotProduct {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) :
    (Matrix.of (fun (_ _ : ι) => (1 : ℝ)) * M).trace =
      dotProduct (fun _ : ι => (1 : ℝ)) (M *ᵥ fun _ => 1) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply, one_mul,
    dotProduct, Matrix.mulVec, mul_one]
  exact Finset.sum_comm

private lemma abs_trace_allOnes_mul_le_of_matOpNormLe {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} {B : ℝ} (hM : Quartet.matOpNormLe M B) :
    |(Matrix.of (fun (_ _ : ι) => (1 : ℝ)) * M).trace| ≤ (Fintype.card ι : ℝ) * B := by
  rw [trace_allOnes_mul_eq_dotProduct]
  have hdot : dotProduct (fun _ : ι => (1 : ℝ)) (fun _ : ι => (1 : ℝ)) = (Fintype.card ι : ℝ) := by
    simp [dotProduct]
  have h := hM.abs_dotProduct_mulVec_le (fun _ : ι => (1 : ℝ)) (fun _ : ι => (1 : ℝ))
  rw [hdot, mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg _), mul_comm] at h
  exact h

/-- Quantitative `O(1 / q)` second-moment comparison between `localX K ^ 2 - (1 / 4) • 1` and
`opB0 K`. -/
theorem abs_trace_centered_sq_sq_sub_trace_opB0_sq_le
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) :
    |((Spectral.localX K ^ 2 - (1 / 4 : ℝ) • 1) ^ 2).trace / (Spectral.localSet K).card -
        (Quartet.opB0 K ^ 2).trace / (Spectral.localSet K).card| ≤
      153 / (16 * (Fintype.card K : ℝ)) := by
  rcases Nat.eq_zero_or_pos (Spectral.localSet K).card with hD0 | hDpos
  · simp only [hD0, Nat.cast_zero, div_zero, sub_self, abs_zero]
    positivity
  · have hD_posR : (0 : ℝ) < ((Spectral.localSet K).card : ℝ) := by exact_mod_cast hDpos
    have hq_pos : (0 : ℝ) < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos (α := K)
    let A := Spectral.localX K ^ 2 - (1 / 4 : ℝ) • 1
    let B := Quartet.opB0 K
    let E := B - A
    have hA : A = B - E := by
      dsimp only [E]
      abel
    have hsq : A ^ 2 - B ^ 2 = E ^ 2 - (B * E + E * B) := by
      simp only [hA, pow_two, Matrix.sub_mul, Matrix.mul_sub]
      abel
    have htr : (A ^ 2).trace - (B ^ 2).trace = (E ^ 2).trace - 2 * (E * B).trace := by
      rw [← Matrix.trace_sub, hsq, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_mul_comm B E]
      ring
    have hE_eq : E = (3 / (4 * (Fintype.card K : ℝ))) • 1 +
        (3 / (2 * (Fintype.card K : ℝ))) • Matrix.of (fun _ _ => (1 : ℝ)) :=
      opB0_sub_centered_sq hq
    have hE_symm : E.IsSymm := by
      rw [hE_eq]
      ext x y
      simp only [Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        Matrix.of_apply, smul_eq_mul]
      by_cases hxy : x = y
      · subst hxy
        rfl
      · simp [hxy, Ne.symm hxy]
    have hE2_nn : 0 ≤ normTrace (E ^ 2) := by
      rw [normTrace, trace_sq_eq_sum_sq_of_isSymm hE_symm]
      exact div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (Nat.cast_nonneg _)
    have hE2_eq : (E ^ 2).trace / ((Spectral.localSet K).card : ℝ) =
        9 / (16 * (Fintype.card K : ℝ)) := by
      have hl2 := opB0_centered_sq_L2 hq hDpos
      have hsq' := congrArg (fun t : ℝ => t ^ 2) hl2
      rw [Real.sq_sqrt hE2_nn, div_pow, mul_pow, Real.sq_sqrt hq_pos.le,
        show (3 : ℝ) ^ 2 = 9 by norm_num, show (4 : ℝ) ^ 2 = 16 by norm_num] at hsq'
      simpa only [normTrace, Fintype.card_coe] using hsq'
    have hEB_le : |(E * B).trace / ((Spectral.localSet K).card : ℝ)| ≤
        9 / (2 * (Fintype.card K : ℝ)) := by
      have hEB : (E * B).trace =
          (3 / (2 * (Fintype.card K : ℝ))) *
            (Matrix.of (fun (_ _ : Spectral.localSet K) => (1 : ℝ)) * B).trace := by
        rw [hE_eq, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul,
          Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
          trace_opB0_eq_zero, mul_zero, zero_add]
      rw [hEB, mul_div_assoc, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < 3 / (2 * (Fintype.card K : ℝ))),
        abs_div, abs_of_pos hD_posR]
      have hJB := abs_trace_allOnes_mul_le_of_matOpNormLe (Quartet.matOpNormLe_opB0 hq)
      rw [Fintype.card_coe] at hJB
      have hdiv : |(Matrix.of (fun (_ _ : Spectral.localSet K) => (1 : ℝ)) * B).trace| /
          ((Spectral.localSet K).card : ℝ) ≤ 3 :=
        (div_le_iff₀ hD_posR).mpr (by linarith)
      exact (mul_le_mul_of_nonneg_left hdiv (by positivity)).trans (le_of_eq (by ring))
    change |(A ^ 2).trace / ((Spectral.localSet K).card : ℝ) -
        (B ^ 2).trace / ((Spectral.localSet K).card : ℝ)| ≤ _
    rw [← sub_div, htr, sub_div, mul_div_assoc, hE2_eq]
    have htri := abs_sub (9 / (16 * (Fintype.card K : ℝ)))
      (2 * ((E * B).trace / ((Spectral.localSet K).card : ℝ)))
    rw [abs_of_pos (by positivity : (0 : ℝ) < 9 / (16 * (Fintype.card K : ℝ))),
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
    linarith [show 9 / (16 * (Fintype.card K : ℝ)) + 2 * (9 / (2 * (Fintype.card K : ℝ))) =
      153 / (16 * (Fintype.card K : ℝ)) by ring]

/-- Unconditional `O(1 / p)` comparison of the raw cross trace `(rawQuartetA * rawQuartetB).trace`
with `(1 - b) * b * (opB0 * opB1).trace`, using the unconditional `‖B₁‖_{2→2} ≤ 3 / 2` bound. -/
theorem abs_trace_rawQuartetA_mul_rawQuartetB_sub_le (b : ℝ) (p : ℕ) [Fact p.Prime]
    (hp4 : p % 4 = 1) :
    |(QuartetWordExpansion.rawQuartetA (ZMod p) b *
          QuartetWordExpansion.rawQuartetB (ZMod p) b).trace /
        (Spectral.localSet (ZMod p)).card -
      (1 - b) * b *
        ((Quartet.opB0 (ZMod p) * Quartet.opB1 (ZMod p)).trace /
          (Spectral.localSet (ZMod p)).card)| ≤
      |1 - b| * |b| * (9 / (4 * (p : ℝ))) := by
  rcases Nat.eq_zero_or_pos (Spectral.localSet (ZMod p)).card with hD0 | hDpos
  · simp only [hD0, Nat.cast_zero, div_zero, mul_zero, sub_self, abs_zero]
    positivity
  · have hD_posR : (0 : ℝ) < ((Spectral.localSet (ZMod p)).card : ℝ) := by exact_mod_cast hDpos
    have hq : Fintype.card (ZMod p) % 4 = 1 := by simpa [ZMod.card] using hp4
    let A := Spectral.localX (ZMod p) ^ 2 - (1 / 4 : ℝ) • 1
    let B₀ := Quartet.opB0 (ZMod p)
    let B₁ := Quartet.opB1 (ZMod p)
    let E := B₀ - A
    have hE_eq : E = (3 / (4 * (p : ℝ))) • 1 +
        (3 / (2 * (p : ℝ))) • Matrix.of (fun _ _ => (1 : ℝ)) := by
      simpa only [ZMod.card] using opB0_sub_centered_sq hq
    have hdiff : (QuartetWordExpansion.rawQuartetA (ZMod p) b *
          QuartetWordExpansion.rawQuartetB (ZMod p) b).trace -
        (1 - b) * b * (B₀ * B₁).trace = -((1 - b) * b) * (E * B₁).trace := by
      have hEA : A - B₀ = -E := by
        dsimp only [E]
        abel
      rw [QuartetWordExpansion.rawQuartetA, QuartetWordExpansion.rawQuartetB, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul, ← mul_sub, ← Matrix.trace_sub,
        ← Matrix.sub_mul, hEA, neg_mul, Matrix.trace_neg]
      ring
    have hEB1 : (E * B₁).trace =
        (3 / (2 * (p : ℝ))) *
          (Matrix.of (fun (_ _ : Spectral.localSet (ZMod p)) => (1 : ℝ)) * B₁).trace := by
      rw [hE_eq, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul,
        Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
        trace_opB1_eq_zero, mul_zero, zero_add]
    have hJB1 := abs_trace_allOnes_mul_le_of_matOpNormLe (matOpNormLe_opB1_unconditional p hp4)
    rw [Fintype.card_coe] at hJB1
    have hdiv_JB1 :
        |(Matrix.of (fun (_ _ : Spectral.localSet (ZMod p)) => (1 : ℝ)) * B₁).trace| /
            ((Spectral.localSet (ZMod p)).card : ℝ) ≤ 3 / 2 :=
      (div_le_iff₀ hD_posR).mpr (by linarith)
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
    have hEB1_div : |(E * B₁).trace / ((Spectral.localSet (ZMod p)).card : ℝ)| ≤
        9 / (4 * (p : ℝ)) := by
      rw [hEB1, mul_div_assoc, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < 3 / (2 * (p : ℝ))), abs_div, abs_of_pos hD_posR]
      exact (mul_le_mul_of_nonneg_left hdiv_JB1 (by positivity)).trans (le_of_eq (by ring))
    have hrew :
        (QuartetWordExpansion.rawQuartetA (ZMod p) b *
            QuartetWordExpansion.rawQuartetB (ZMod p) b).trace /
          ((Spectral.localSet (ZMod p)).card : ℝ) -
        (1 - b) * b * ((B₀ * B₁).trace / ((Spectral.localSet (ZMod p)).card : ℝ)) =
        -((1 - b) * b) * ((E * B₁).trace / ((Spectral.localSet (ZMod p)).card : ℝ)) := by
      rw [← mul_div_assoc, ← sub_div, hdiff, mul_div_assoc]
    change |(QuartetWordExpansion.rawQuartetA (ZMod p) b *
            QuartetWordExpansion.rawQuartetB (ZMod p) b).trace /
          ((Spectral.localSet (ZMod p)).card : ℝ) -
        (1 - b) * b * ((B₀ * B₁).trace / ((Spectral.localSet (ZMod p)).card : ℝ))| ≤ _
    rw [hrew, abs_mul, abs_neg, abs_mul]
    exact mul_le_mul_of_nonneg_left hEB1_div (by positivity)

/-- Unconditional `O(1 / p)` reduction of the untwisted second moment of
`rawQuartetA + rawQuartetB` to the exact quadratic combination
`((1 - b)² + b²) * Tr(B₀²) / |D| + 2 (1 - b) b * Tr(B₀ B₁) / |D|`, mirroring the
`((1 - b)² + b²)` coefficient structure of `quartetFreeMoment_two`. -/
theorem abs_trace_rawSignSum_sq_sub_le (b : ℝ) (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1) :
    let R := QuartetWordExpansion.rawQuartetA (ZMod p) b +
      QuartetWordExpansion.rawQuartetB (ZMod p) b
    |(R ^ 2).trace / (Spectral.localSet (ZMod p)).card -
        (((1 - b) ^ 2 + b ^ 2) *
            ((Quartet.opB0 (ZMod p) ^ 2).trace / (Spectral.localSet (ZMod p)).card) +
          2 * (1 - b) * b *
            ((Quartet.opB0 (ZMod p) * Quartet.opB1 (ZMod p)).trace /
              (Spectral.localSet (ZMod p)).card))| ≤
      ((1 - b) ^ 2 * (153 / 16 : ℝ) + |1 - b| * |b| * (9 / 2 : ℝ)) / (p : ℝ) := by
  intro R
  have hq : Fintype.card (ZMod p) % 4 = 1 := by simpa [ZMod.card] using hp4
  let A := QuartetWordExpansion.rawQuartetA (ZMod p) b
  let B := QuartetWordExpansion.rawQuartetB (ZMod p) b
  have hR2 : (R ^ 2).trace = (A ^ 2).trace + 2 * (A * B).trace + (B ^ 2).trace := by
    have hexp : R ^ 2 = A ^ 2 + A * B + B * A + B ^ 2 := by
      dsimp only [R]
      rw [pow_two (A + B), pow_two A, pow_two B, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
      abel
    rw [hexp, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_mul_comm B A]
    ring
  have hA2 : (A ^ 2).trace =
      (1 - b) ^ 2 * ((Spectral.localX (ZMod p) ^ 2 - (1 / 4 : ℝ) • 1) ^ 2).trace := by
    rw [pow_two A]
    dsimp only [A]
    rw [QuartetWordExpansion.rawQuartetA, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      ← pow_two, ← pow_two, Matrix.trace_smul, smul_eq_mul]
  have hB2 : (B ^ 2).trace = b ^ 2 * (Quartet.opB0 (ZMod p) ^ 2).trace := by
    rw [pow_two B]
    dsimp only [B]
    rw [QuartetWordExpansion.rawQuartetB, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      ← pow_two, ← pow_two, Matrix.trace_smul, smul_eq_mul, trace_opB1_sq_eq_trace_opB0_sq hq]
  have hsplit :
      (R ^ 2).trace / ((Spectral.localSet (ZMod p)).card : ℝ) -
        (((1 - b) ^ 2 + b ^ 2) *
            ((Quartet.opB0 (ZMod p) ^ 2).trace / ((Spectral.localSet (ZMod p)).card : ℝ)) +
          2 * (1 - b) * b *
            ((Quartet.opB0 (ZMod p) * Quartet.opB1 (ZMod p)).trace /
              ((Spectral.localSet (ZMod p)).card : ℝ))) =
        (1 - b) ^ 2 *
            (((Spectral.localX (ZMod p) ^ 2 - (1 / 4 : ℝ) • 1) ^ 2).trace /
                ((Spectral.localSet (ZMod p)).card : ℝ) -
              (Quartet.opB0 (ZMod p) ^ 2).trace / ((Spectral.localSet (ZMod p)).card : ℝ)) +
          2 * ((A * B).trace / ((Spectral.localSet (ZMod p)).card : ℝ) -
            (1 - b) * b *
              ((Quartet.opB0 (ZMod p) * Quartet.opB1 (ZMod p)).trace /
                ((Spectral.localSet (ZMod p)).card : ℝ))) := by
    rw [hR2, hA2, hB2]
    ring
  rw [hsplit]
  have h1 := abs_trace_centered_sq_sq_sub_trace_opB0_sq_le hq
  rw [ZMod.card] at h1
  have h2 := abs_trace_rawQuartetA_mul_rawQuartetB_sub_le b p hp4
  have htri := abs_add_le
    ((1 - b) ^ 2 *
      (((Spectral.localX (ZMod p) ^ 2 - (1 / 4 : ℝ) • 1) ^ 2).trace /
          ((Spectral.localSet (ZMod p)).card : ℝ) -
        (Quartet.opB0 (ZMod p) ^ 2).trace / ((Spectral.localSet (ZMod p)).card : ℝ)))
    (2 * ((A * B).trace / ((Spectral.localSet (ZMod p)).card : ℝ) -
      (1 - b) * b *
        ((Quartet.opB0 (ZMod p) * Quartet.opB1 (ZMod p)).trace /
          ((Spectral.localSet (ZMod p)).card : ℝ))))
  rw [abs_mul, abs_of_nonneg (sq_nonneg (1 - b)), abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
  have hm1 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (1 - b))
  have hm2 : 2 * |(A * B).trace / ((Spectral.localSet (ZMod p)).card : ℝ) -
      (1 - b) * b * ((Quartet.opB0 (ZMod p) * Quartet.opB1 (ZMod p)).trace /
        ((Spectral.localSet (ZMod p)).card : ℝ))| ≤
      2 * (|1 - b| * |b| * (9 / (4 * (p : ℝ)))) :=
    mul_le_mul_of_nonneg_left h2 (by norm_num)
  have hsum :
      (1 - b) ^ 2 * (153 / (16 * (p : ℝ))) + 2 * (|1 - b| * |b| * (9 / (4 * (p : ℝ)))) =
        ((1 - b) ^ 2 * (153 / 16 : ℝ) + |1 - b| * |b| * (9 / 2 : ℝ)) / (p : ℝ) := by ring
  linarith

/-- Unconditional uniform bounds `0 ≤ ((opB0 (ZMod p)) ^ 2).trace / |D| ≤ 9 / 16` over all primes
`p ≡ 1 (mod 4)`. -/
theorem trace_opB0_sq_div_card_nonneg_and_le (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1) :
    0 ≤ (Quartet.opB0 (ZMod p) ^ 2).trace / (Spectral.localSet (ZMod p)).card ∧
      (Quartet.opB0 (ZMod p) ^ 2).trace / (Spectral.localSet (ZMod p)).card ≤ 9 / 16 := by
  have hq : Fintype.card (ZMod p) % 4 = 1 := by simpa [ZMod.card] using hp4
  have hnn : 0 ≤ (Quartet.opB0 (ZMod p) ^ 2).trace / (Spectral.localSet (ZMod p)).card := by
    rw [trace_sq_eq_sum_sq_of_isSymm (Quartet.opB0_isSymm hq)]
    exact div_nonneg
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Nat.cast_nonneg _)
  refine ⟨hnn, ?_⟩
  rcases Nat.eq_zero_or_pos (Spectral.localSet (ZMod p)).card with hD0 | hDpos
  · simp only [hD0, Nat.cast_zero, div_zero]
    norm_num
  · have hD_posR : (0 : ℝ) < ((Spectral.localSet (ZMod p)).card : ℝ) := by exact_mod_cast hDpos
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
    have h4 := Spectral.four_mul_card_localSet (K := ZMod p) hq
    rw [ZMod.card] at h4
    have hD_le : ((Spectral.localSet (ZMod p)).card : ℝ) ≤ (p : ℝ) / 4 := by
      have h4' : 4 * ((Spectral.localSet (ZMod p)).card : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast (by omega : 4 * (Spectral.localSet (ZMod p)).card ≤ p)
      linarith
    have hsq_le : ∀ x y : Spectral.localSet (ZMod p),
        (Quartet.opB0 (ZMod p) x y) ^ 2 ≤ 9 / (4 * (p : ℝ)) := fun x y => by
      have h1 : (Quartet.opB0 (ZMod p) x y) ^ 2 ≤ (3 / (2 * Real.sqrt (p : ℝ))) ^ 2 := by
        rw [← sq_abs (Quartet.opB0 (ZMod p) x y)]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_opB0_entry_le hp4 x y) 2
      refine h1.trans (le_of_eq ?_)
      rw [div_pow, mul_pow, Real.sq_sqrt hp_pos.le,
        show (3 : ℝ) ^ 2 = 9 by norm_num, show (2 : ℝ) ^ 2 = 4 by norm_num]
    have htr_le : (Quartet.opB0 (ZMod p) ^ 2).trace ≤
        ((Spectral.localSet (ZMod p)).card : ℝ) ^ 2 * (9 / (4 * (p : ℝ))) := by
      rw [trace_sq_eq_sum_sq_of_isSymm (Quartet.opB0_isSymm hq)]
      calc ∑ x : Spectral.localSet (ZMod p), ∑ y : Spectral.localSet (ZMod p),
              (Quartet.opB0 (ZMod p) x y) ^ 2
          ≤ ∑ _x : Spectral.localSet (ZMod p), ∑ _y : Spectral.localSet (ZMod p),
              (9 / (4 * (p : ℝ))) :=
            Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hsq_le x y
        _ = ((Spectral.localSet (ZMod p)).card : ℝ) ^ 2 * (9 / (4 * (p : ℝ))) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
            ring
    calc (Quartet.opB0 (ZMod p) ^ 2).trace / ((Spectral.localSet (ZMod p)).card : ℝ)
        ≤ (((Spectral.localSet (ZMod p)).card : ℝ) ^ 2 * (9 / (4 * (p : ℝ)))) /
            ((Spectral.localSet (ZMod p)).card : ℝ) :=
          div_le_div_of_nonneg_right htr_le hD_posR.le
      _ = ((Spectral.localSet (ZMod p)).card : ℝ) * (9 / (4 * (p : ℝ))) := by
          rw [sq, mul_assoc, mul_div_cancel_left₀ _ hD_posR.ne']
      _ ≤ ((p : ℝ) / 4) * (9 / (4 * (p : ℝ))) :=
          mul_le_mul_of_nonneg_right hD_le (by positivity)
      _ = 9 / 16 := by
          rw [show ((p : ℝ) / 4) * (9 / (4 * (p : ℝ))) = (9 / 16) * ((p : ℝ) / (p : ℝ)) by ring,
            div_self hp_pos.ne', mul_one]

end SecondMomentIdentities

end Paley.FreeProb.QuartetUnconditionalMellin
