/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.ExteriorLastCross
public import Paley.Higher.CliqueLimitBridge
public import Paley.FreeProb.TwoCopiesRowLimitBridge

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-field chart moments for the final `0.59395` realization

`SignedChainBridge.FinalCliqueRealizationData` asks, on each of the three intervals, for a full
`FinalAssembly.State`.
Its `moments` and `localBound` fields bundle about twenty scalar inequalities on the moment
vector `m : Fin 64 → ℝ`.
This file derives as many of them as possible from finite-field facts that hold for every
clique in every field of order `q ≡ 1 (mod 4)`, passed to the limit along one common family of
cliques, and from the orthogonal (Hoeffding) expansion of the quartet law (Lemma `lem:ex`).
The slot names follow the paper's table: `m 1 = H`, `m 7 = M₁`, `m 8 = M₂`, `m 2 = M₃`,
`m 9 = H₆`, `m 55 = H₈`, `m 11 = T₀`, `m 21 = P₀`, `m 22 = t₃`, `m 25 = (Y₁)₁₁`,
`m 38 = (Y₂)₁₁`, `m 48 = (XX₄)₀₀`, `m 56 = Δ`, `m 57 = W₀`.

* Unconditional facts at a finite field: `0 ≤ H_{2j}` and `H_{2(j+1)} ≤ H_{2j}` for the
 exterior bias moments, `0 ≤ BB`, `0 ≤ P₀`, the rearranged AM–GM bound
 `BB ≤ H / (n / √q)²`, and the conditional Jensen chain `Y₁[1,1] ≤ t₃ ≤ P₀`.
* `ExteriorTraceLimits a m`: one family of finite-field cliques along a filter whose exterior
 traces converge to the slots of `m`.
 From it we derive `0 ≤ H ≤ 1 - c²`, `0 ≤ H₆`, `H₈ ≤ H₆ ≤ H`, `0 ≤ M₂`, `0 ≤ Δ`, `0 ≤ P₀`,
 the Hölder bound `P₀³ ≤ (1 - c²) H₆ H Δ`, the bound `c² M₂ ≤ H` (`LowBounds.second`),
 `LowBounds.jensen` (from the `Y₁[1,1]` and `t₃` traces), and both kernel fields of
 `Replay.Moments` (`kernelDiag`, `kernelMinor`, which also use the next item).
* `AnovaLevels c m`: the levels `v₁, …, v₄ ≥ 0` of the expansion, with `M₀ = (H / c)²`.
 From it we derive `thirdMoment`, `LowBounds.first`, the bound `(H / c)² ≤ M₁` that the
 kernel needs, `MiddleBound`, and the high-interval bound `M₁ ≤ M₂`.
* `ResidualMoments a m l` and `LowResidual a m e`: what remains of `Replay.Moments` and
 `LowBounds`.
 These are the three Gram blocks (`GramBounds`), the exterior Gram block (`gram`), the
 normalization `m 0 = 1`, the box bounds `small` and `long`, and on the first interval
 `LowBounds.cross` (`|T₀ - c H₆| ≤ H / c`), `square` (`0 ≤ (Y₂)₁₁`) and `fourth`
 (`c² (XX₄)₀₀ ≤ H²`, Lemma `lem:comm`), together with the two trace limits for slots 22, 25.
* `ChartCore a p H`: the fields of `FinalAssembly.State` other than `moments` and
 `localBound`, copied verbatim: the mean, exterior and deviation laws, the chart identities
 and the signed and tree source estimate (`upper`).
 This is where `thm:open`, `lem:marginal` and `lem:chart` enter, and nothing here derives it.
* `ChartState`, `moments_of_chart` and `ChartState.toState`.
* `FinalChartMomentInput` and its consequences: `FinalCliqueRealizationData`, `Paley.main`
 at `0.59395`, the seventeen coarser bounds of Table 1, and Row 12 (`5 / 8`).
* Non-vacuity: `AnovaLevels.exists_of_H` and `anova_and_derived_consistent` show that the
 ANOVA levels and every derived scalar constraint hold together for each `H ∈ [0, 1 - c²]`.

`FinalChartMomentInput` implies `FinalCliqueRealizationData` but is not implied by it: it
replaces the derived inequalities by the identification of the corresponding slots as limits
of finite-field traces along one family of cliques, as the paper does in Appendix E.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.Higher.FinalCliqueChartBridge

open Filter Finset Matrix MeasureTheory Topology
open Paley.Higher.FinalAssembly Paley.Higher.SignedChainBridge Paley.Spectral Paley.Tree
open scoped BigOperators

/-! ## Unconditional finite-field exterior facts -/

section FiniteField

open Exterior

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {S : Finset (Option K)}

/-- Every exterior bias moment is nonnegative. -/
theorem moment_nonneg (hq : Fintype.card K % 4 = 1) (j : ℕ) : 0 ≤ moment S j := by
  unfold moment
  refine mul_nonneg (by positivity) (sum_nonneg fun z _ => ?_)
  exact pow_nonneg (biasSq_mem hq z).1 j

/-- The exterior bias moments decrease: `H_{2(j+1)} ≤ H_{2j}`, since `0 ≤ f² ≤ 1`. -/
theorem moment_succ_le (hq : Fintype.card K % 4 = 1) (j : ℕ) :
    moment S (j + 1) ≤ moment S j := by
  unfold moment
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => ?_) (by positivity)
  obtain ⟨h0, h1⟩ := biasSq_mem (S := S) hq z
  rw [pow_succ]
  exact mul_le_of_le_one_right (pow_nonneg h0 j) h1

/-- The squared bias pairing is nonnegative. -/
theorem BB_nonneg (S : Finset (Option K)) : 0 ≤ BB S := by
  unfold BB
  exact div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)

/-- The Hölder pairing `P₀` is nonnegative. -/
theorem P₀_nonneg (S : Finset (Option K)) : 0 ≤ P₀ S := by
  unfold P₀
  exact sum_nonneg fun z _ => mul_nonneg (sq_nonneg _) (power_nonneg _ _ _)

/-- The AM–GM bound of `BB_le`, solved for `BB`. -/
theorem BB_le_div (hq : Fintype.card K % 4 = 1) (hs : S.Nonempty) :
    BB S ≤ moment S 2 / ((S.card : ℝ) / Real.sqrt (Fintype.card K)) ^ 2 := by
  have hn : 0 < (S.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  have hp : 0 < Real.sqrt (Fintype.card K : ℝ) := Real.sqrt_pos.mpr (by positivity)
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact BB_le hq hs

/-- The middle term of the conditional Jensen chain `Y₁[1,1] ≤ t₃ ≤ P₀` (slot 22). -/
def t₃ (S : Finset (Option K)) : ℝ :=
  ∑ z ∈ Sᶜ, biasSq S z * (𝔼 j : S, (𝔼 i : S, LastCross.R S i j z) ^ 2)

/-- First conditional Jensen step: `Y₁[1,1] ≤ t₃`, for every nonempty set. -/
theorem Y₁₁_le_t₃ (hs : S.Nonempty) : Y₁₁ S ≤ t₃ S := by
  let _ : Nonempty S := hs.to_subtype
  exact (jensen_chain (Sᶜ) (cliqueBias K S) (fun z (i j : S) => LastCross.R S i j z)).1

/-- Second conditional Jensen step: `t₃ ≤ P₀`, for every nonempty clique. -/
theorem t₃_le_P₀ (hq : Fintype.card K % 4 = 1) (hs : S.Nonempty)
    (hc : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → projConfR K a b = 1) : t₃ S ≤ P₀ S := by
  let _ : Nonempty S := hs.to_subtype
  have hJ := jensen_chain (Sᶜ) (cliqueBias K S) (fun z (i j : S) => LastCross.R S i j z)
  refine hJ.2.trans_eq ?_
  have he (a : Option K → ℝ) : (𝔼 j : S, a j) = 𝔼 j ∈ S, a j := by
    rw [expect_eq_sum_div_card, expect_eq_sum_div_card, card_univ, Fintype.card_coe,
      ← sum_attach S a]
    rfl
  refine sum_congr rfl fun z _ => congrArg (biasSq S z * ·) ?_
  simp only [powerRow, part_eq hq hc]
  rw [expect_comm]
  exact (he (fun i => 𝔼 j : S, LastCross.R S i j z ^ 2)).trans
    (expect_congr rfl fun i _ => he (fun j => LastCross.R S i j z ^ 2))

end FiniteField

/-! ## Exterior trace limits along one common family of cliques -/

section TraceLimits

open Exterior

/-- One family of finite-field cliques along a filter whose exterior traces converge to the
slots of `m`: `H = m 1`, `H₆ = m 9`, `H₈ = m 55`, `M₁ = m 7` (`BD`), `M₂ = m 8` (`BB`),
`P₀ = m 21`, `Δ = m 56` through the quartet mean square, and the two cross pairings `AC'` and
`AE'` at the cutoff `δ`.
The normalizations are exactly those of `Replay.kernel_of_exterior_limits` and
`ExteriorLimit.holder`. -/
structure ExteriorTraceLimits (a : Replay) (m : Fin 64 → ℝ) : Type 1 where
  ι : Type
  l : Filter ι
  [neBot : l.NeBot]
  K : ι → Type
  [field : ∀ i, Field (K i)]
  [fintype : ∀ i, Fintype (K i)]
  [decEq : ∀ i, DecidableEq (K i)]
  S : ∀ i, Finset (Option (K i))
  δ : ι → ℝ
  hq : ∀ i, Fintype.card (K i) % 4 = 1
  hn : ∀ i, 2 ≤ (S i).card
  hcl : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, x ≠ y → projConfR (K i) x y = 1
  hx : Tendsto (fun i => ((S i).card : ℝ)⁻¹) l (𝓝 0)
  hr : Tendsto (fun i => ((S i).card : ℝ) / Real.sqrt (Fintype.card (K i))) l
    (𝓝 (a.q.c : ℝ))
  hm : Tendsto (fun i => quartetMeanSq (S i)) l (𝓝 (m 56 + 2 * m 1 + (a.q.c : ℝ) ^ 2))
  hd : Tendsto δ l (𝓝 0)
  hdp : ∀ i, 0 < δ i
  hcut : Tendsto (fun i => (((S i).card : ℝ) * δ i ^ 2)⁻¹) l (𝓝 0)
  hH : Tendsto (fun i => moment (S i) 2) l (𝓝 (m 1))
  h₆ : Tendsto (fun i => moment (S i) 3) l (𝓝 (m 9))
  h₈ : Tendsto (fun i => moment (S i) 4) l (𝓝 (m 55))
  h₂ : Tendsto (fun i => BB (S i)) l (𝓝 (m 8))
  h₁ : Tendsto (fun i => BD (S i)) l (𝓝 (m 7))
  hP : Tendsto (fun i => P₀ (S i)) l (𝓝 (m 21))
  hac : Tendsto (fun i => cross (S i) (δ i) (cliqueCorrH (K i) (S i))) l
    (𝓝 (4 * m 57 - 3 * ((a.q.c : ℝ) * m 1 + m 3) - a.q.c * m 9))
  hae : Tendsto (fun i => cross (S i) (δ i)
    (fun z u => cliqueBias (K i) (S i) z * cliqueBias (K i) (S i) u)) l
    (𝓝 (m 11 - a.q.c * m 9))

namespace ExteriorTraceLimits

attribute [instance] ExteriorTraceLimits.neBot ExteriorTraceLimits.field
  ExteriorTraceLimits.fintype ExteriorTraceLimits.decEq

variable {a : Replay} {m : Fin 64 → ℝ} (e : ExteriorTraceLimits a m)
include e

theorem nonempty (i : e.ι) : (e.S i).Nonempty :=
  card_pos.mp (lt_of_lt_of_le (by decide) (e.hn i))

/-- `0 ≤ H` (`Moments.H`). -/
theorem H_nonneg : 0 ≤ m 1 :=
  ge_of_tendsto' e.hH fun i => moment_nonneg (e.hq i) 2

/-- The shifted clique ratio `(n - 1) / √q` has the same limit `c`. -/
theorem cliqueCp_tendsto : Tendsto (fun i => cliqueCp (e.S i)) e.l (𝓝 (a.q.c : ℝ)) := by
  have h := e.hr.sub (e.hx.mul e.hr)
  rw [zero_mul, sub_zero] at h
  refine h.congr fun i => ?_
  have hn : 0 < ((e.S i).card : ℝ) := Nat.cast_pos.mpr (e.nonempty i).card_pos
  unfold cliqueCp
  field_simp

/-- `H ≤ 1 - c²`, from `H₄ ≤ H₂ = 1 - c_p²`. -/
theorem H_le : m 1 ≤ 1 - (a.q.c : ℝ) ^ 2 :=
  le_of_tendsto_of_tendsto' e.hH ((e.cliqueCp_tendsto.pow 2).const_sub 1) fun i =>
    (moment_succ_le (e.hq i) 1).trans_eq (moment_one (e.hq i) (e.nonempty i) (e.hcl i))

/-- `0 ≤ H₆` (`Moments.h6`). -/
theorem h6 : 0 ≤ m 9 :=
  ge_of_tendsto' e.h₆ fun i => moment_nonneg (e.hq i) 3

/-- `H₈ ≤ H₆` (`Moments.h8`). -/
theorem h8 : m 55 ≤ m 9 :=
  le_of_tendsto_of_tendsto' e.h₈ e.h₆ fun i => moment_succ_le (e.hq i) 3

/-- `H₆ ≤ H`. -/
theorem h6_le_H : m 9 ≤ m 1 :=
  le_of_tendsto_of_tendsto' e.h₆ e.hH fun i => moment_succ_le (e.hq i) 2

/-- `0 ≤ M₂`. -/
theorem M₂_nonneg : 0 ≤ m 8 :=
  ge_of_tendsto' e.h₂ fun _ => BB_nonneg _

/-- `0 ≤ Δ` (`Moments.delta`), from the nonnegative rank cost of the moderate kernel. -/
theorem delta (hc : 0 < (a.q.c : ℝ)) : 0 ≤ m 56 := by
  obtain ⟨u, hu, hle⟩ := ExteriorLimit.rank_limit KernelRow.moderate hc e.hq e.hn e.hcl e.hx
    e.hr e.hm e.hd e.hdp e.hcut e.hH
  exact ge_of_tendsto hu (hle.mono fun i hi =>
    (finite_kernel (S := e.S i) KernelRow.moderate (e.δ i) (e.hq i)).1.trans hi)

/-- `0 ≤ P₀` and the Hölder bound `P₀³ ≤ (1 - c²) H₆ H Δ` (`Moments.P`,
`Moments.holderBound`). -/
theorem holder (hc : 0 < (a.q.c : ℝ)) :
    0 ≤ m 21 ∧ m 21 ^ 3 ≤ (1 - (a.q.c : ℝ) ^ 2) * m 9 * m 1 * m 56 :=
  ExteriorLimit.holder hc e.hq e.hn e.hcl e.hx e.hr e.hm e.hH e.h₆ e.hP

/-- The second-moment bound `c² M₂ ≤ H`. -/
theorem second : (a.q.c : ℝ) ^ 2 * m 8 ≤ m 1 :=
  ExteriorLimit.BB_limit e.hq e.nonempty e.hr e.hH e.h₂

/-- `M₂ ≤ H / c²` (the form of `LowBounds.second`). -/
theorem second_div (hc : 0 < (a.q.c : ℝ)) : m 8 ≤ m 1 / (a.q.c : ℝ) ^ 2 := by
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact e.second

/-- Both kernel fields of `Replay.Moments` (`kernelDiag`, `kernelMinor`). -/
theorem kernel (hone : m 0 = 1) (hc : 0 < (a.q.c : ℝ)) (hJ : (m 1 / (a.q.c : ℝ)) ^ 2 ≤ m 7)
    (hi : a.hi ≠ 0 → m 1 ∈ Set.Icc (a.lo : ℝ) a.hi) :
    0 ≤ value a.kernelNorm m ∧
      (4 * m 57 - 3 * ((a.q.c : ℝ) * m 1 + m 3) - m 11) ^ 2 ≤
        m 56 * value a.kernelNorm m :=
  Replay.kernel_of_exterior_limits a m hone hc hJ hi e.hq e.hn e.hcl e.hx e.hr e.hm e.hd e.hdp
    e.hcut e.hH e.h₆ e.h₈ e.h₂ e.h₁ e.hac e.hae

/-- The conditional Jensen bound `Y₁[1,1] ≤ t₃` (`LowBounds.jensen`) from the limits of the
two finite-field traces. -/
theorem jensen {Y T : ℝ} (hY : Tendsto (fun i => Y₁₁ (e.S i)) e.l (𝓝 Y))
    (hT : Tendsto (fun i => t₃ (e.S i)) e.l (𝓝 T)) : Y ≤ T :=
  le_of_tendsto_of_tendsto' hY hT fun i => Y₁₁_le_t₃ (e.nonempty i)

end ExteriorTraceLimits

end TraceLimits

/-! ## ANOVA levels of the quartet law -/

section Anova

/-- The ANOVA decomposition of the quartet law at ratio `c`: the constant level is `(H / c)²`
and the four higher levels `v₁, …, v₄` are nonnegative, with `M₁ = m 7`, `M₂ = m 8`,
`M₃ = m 2` and `Δ = m 56`.
This is the normalization of `SignedChainBridge.anova_final_moment_bounds`. -/
def AnovaLevels (c : ℝ) (m : Fin 64 → ℝ) : Prop :=
  ∃ v₁ v₂ v₃ v₄ : ℝ, 0 ≤ v₁ ∧ 0 ≤ v₂ ∧ 0 ≤ v₃ ∧ 0 ≤ v₄ ∧
    m 7 = (m 1 / c) ^ 2 + 1 / 4 * v₁ ∧
    m 8 = (m 1 / c) ^ 2 + 1 / 2 * v₁ + 1 / 6 * v₂ ∧
    m 2 = (m 1 / c) ^ 2 + 3 / 4 * v₁ + 1 / 2 * v₂ + 1 / 4 * v₃ ∧
    m 56 = (m 1 / c) ^ 2 + v₁ + v₂ + v₃ + v₄

namespace AnovaLevels

variable {c : ℝ} {m : Fin 64 → ℝ}

/-- `0 ≤ Δ`, `0 ≤ M₁ ≤ M₂`, `thirdMoment`, and the middle lower bound before the secant. -/
theorem bounds (h : AnovaLevels c m) :
    0 ≤ m 56 ∧ 0 ≤ m 7 ∧ m 7 ≤ m 8 ∧
      (m 1 / c) ^ 2 ≤ m 2 - 3 * m 8 + 3 * m 7 ∧
      2 * m 7 - (m 1 / c) ^ 2 ≤ m 8 := by
  obtain ⟨v₁, v₂, v₃, v₄, h₁, h₂, h₃, h₄, h7, h8, h2, h56⟩ := h
  exact anova_final_moment_bounds h₁ h₂ h₃ h₄ h7 h8 h2 h56

/-- The Jensen bound `(H / c)² ≤ M₁` used by the kernel. -/
theorem jensen (h : AnovaLevels c m) : (m 1 / c) ^ 2 ≤ m 7 := by
  obtain ⟨v₁, _, _, _, h₁, _, _, _, h7, _⟩ := h
  rw [h7]
  linarith

/-- `MiddleBound` on the middle interval. -/
theorem middleBound (h : AnovaLevels (59395 / 100000) m)
    (hH : m 1 ∈ Set.Icc (161 / 100000) (6 / 1000)) : MiddleBound m := by
  obtain ⟨v₁, v₂, v₃, v₄, h₁, h₂, h₃, h₄, h7, h8, h2, h56⟩ := h
  exact middleBound_of_anova_levels hH h₁ h₂ h₃ h₄ h7 h8 h2 h56

/-- Non-vacuity: every value of `H` has a moment vector with ANOVA levels. -/
theorem exists_of_H (c H : ℝ) : ∃ m : Fin 64 → ℝ, m 1 = H ∧ AnovaLevels c m := by
  refine ⟨fun i => if i = 1 then H else (H / c) ^ 2, rfl, 0, 0, 0, 0, le_rfl, le_rfl, le_rfl,
    le_rfl, ?_, ?_, ?_, ?_⟩ <;> simp

end AnovaLevels

end Anova

/-! ## The residual moment hypotheses and the chart state -/

section ChartState

/-- The fields of `Replay.Moments` that are not derived here: the three Gram blocks, the
normalization `m 0 = 1`, the exterior Gram block, and the box bounds. -/
structure ResidualMoments (a : Replay) (m : Fin 64 → ℝ) (l : Fin 25 → ℝ) : Prop where
  gramBounds : a.GramBounds m
  one : m 0 = 1
  gram : (readGram a.exterior m).PosSemidef
  small : ∀ i : Fin 64, 7 ≤ i.val → i.val < 56 → |m i| ≤ 4
  long : ∀ i, |l i| ≤ 4

/-- What remains of `LowBounds` on the first interval: three scalar inequalities and the
identification of slots 25 and 22 as the limits of `Y₁[1,1]` and `t₃` along the same family.
`LowBounds.first` and `LowBounds.second` are derived. -/
structure LowResidual (a : Replay) (m : Fin 64 → ℝ) (e : ExteriorTraceLimits a m) : Prop where
  cross : |m 11 - (59395 / 100000) * m 9| ≤ m 1 / (59395 / 100000)
  square : 0 ≤ m 38
  fourth : (59395 / 100000) ^ 2 * m 48 ≤ m 1 ^ 2
  hY : Tendsto (fun i => Exterior.Y₁₁ (e.S i)) e.l (𝓝 (m 25))
  hT : Tendsto (fun i => t₃ (e.S i)) e.l (𝓝 (m 22))

/-- No residual local bound (middle and high intervals). -/
def NoResidual (a : Replay) (m : Fin 64 → ℝ) (_ : ExteriorTraceLimits a m) : Prop := True

/-- The fields of `FinalAssembly.State` other than `moments` and `localBound`: the mean,
exterior and deviation laws, the chart, and the signed and tree source estimate. -/
structure ChartCore (a : Replay) (p : Mega9OuterParams) (H : ℝ) where
  Ω : Type
  Γ : Type
  Λ : Type
  ι : Type
  [measI : MeasurableSpace Ω]
  [measE : MeasurableSpace Γ]
  [measD : MeasurableSpace Λ]
  [finite : Fintype ι]
  μ : Measure Ω
  [prob : IsProbabilityMeasure μ]
  ν : Measure Γ
  κ : Measure Λ
  t : Ω → ℝ
  s : Γ → ℝ
  r : Λ → ℝ
  y : Ω → Fin 3 → ℝ
  z₁ : Ω → Fin 3 → ℝ
  z₂ : Ω → Fin 3 → ℝ
  w : Γ → Fin 5 → ℝ
  d : Λ → Fin 3 → ℝ
  x : ι → Fin 5 → ℝ
  v : ι → Fin 5 → ℝ
  m : Fin 64 → ℝ
  l : Fin 25 → ℝ
  atH : m 1 = H
  mean : p.c * (∫ i, t i - p.c ∂μ) = m 1
  second : (∫ i, (t i - p.c) ^ 2 ∂μ) = m 56
  chart : (∫ i, z₁ i 0 ^ 2 ∂μ) = m 2
  hW : m 57 ≤ ∫ j, s j * (w j 0) ^ 2 ∂ν
  ht : ∀ᵐ i ∂μ, t i ∈ Set.Icc (-2 : ℝ) 2
  hs : ∀ᵐ j ∂ν, s j ∈ Set.Icc (-2 : ℝ) 2
  hu : ∀ᵐ k ∂κ, r k ∈ Set.Icc (-2 : ℝ) 2
  ii : Integrable (fun i => mega9Energy p (t i) (mega9W p.c (t i) *ᵥ mega9Lift (y i))) μ
  ie : Integrable (fun j => mega9Energy p (s j) (mega9WE *ᵥ w j)) ν
  idv : Integrable (fun k => mega9Energy p (r k) (mega9Wd p.c (r k) *ᵥ d k)) κ
  ik : Integrable (fun i => mega9StarForm p (t i) (mega9Lift (y i))) μ
  ip : Integrable (fun i => mega9Pair p (t i) (y i) (y i)) μ
  ikd : Integrable (fun k => mega9StarForm p (r k) (mega9Iota *ᵥ d k)) κ
  ipd : Integrable (fun k => mega9Pair p (r k) (d k) (d k)) κ
  ike : Integrable (fun j => w j ⬝ᵥ mega9KE p (s j) *ᵥ w j) ν
  iMean : Integrable (fun i => t i - p.c) μ
  iSecond : Integrable (fun i => (t i - p.c) ^ 2) μ
  iChart : Integrable (fun i => z₁ i 0 ^ 2) μ
  iW : Integrable (fun j => s j * (w j 0) ^ 2) ν
  iInside : Integrable (fun i => mega9StarForm (uncharged p) (t i) (mega9Lift (z₁ i))) μ
  iOutside : Integrable (fun j => w j ⬝ᵥ mega9KE (uncharged p) (s j) *ᵥ w j) ν
  star : (∫ i, mega9StarForm p (t i) (mega9Lift (y i)) ∂μ) +
      (∫ k, mega9StarForm p (r k) (mega9Iota *ᵥ d k) ∂κ) =
      ∫ i, mega9StarForm p (t i) (mega9Lift (z₁ i)) ∂μ
  pair : 3 * (∫ i, mega9Pair p (t i) (y i) (y i) ∂μ) -
      (∫ k, mega9Pair p (r k) (d k) (d k) ∂κ) = 3 * ∫ i, mega9Pair p (t i) (z₁ i) (z₂ i) ∂μ
  upper : (∫ i, mega9Energy p (t i) (mega9W p.c (t i) *ᵥ mega9Lift (y i)) ∂μ) +
      (∫ k, mega9Energy p (r k) (mega9Wd p.c (r k) *ᵥ d k) ∂κ) +
      (∫ j, mega9Energy p (s j) (mega9WE *ᵥ w j) ∂ν) ≤
      sourceCost a p m l
        (∫ i, mega9StarForm (uncharged p) (t i) (mega9Lift (z₁ i)) ∂μ)
        (∫ i, mega9Pair p (t i) (z₁ i) (z₂ i) ∂μ)
        (∫ j, w j ⬝ᵥ mega9KE (uncharged p) (s j) *ᵥ w j ∂ν)
        (∫ j, s j * (w j 0) ^ 2 ∂ν) +
        ∑ i, (2 * (x i ⬝ᵥ mega9ZV p *ᵥ v i) -
          (x i ⬝ᵥ p.xi *ᵥ x i + 3 * (v i ⬝ᵥ p.rho *ᵥ v i)))


/-- A chart core together with the exterior trace limits, the ANOVA levels, the residual
moments, and the interval-specific residual `B`. -/
structure ChartState (a : Replay) (p : Mega9OuterParams) (H : ℝ)
    (B : (m : Fin 64 → ℝ) → ExteriorTraceLimits a m → Prop) extends ChartCore a p H where
  ext : ExteriorTraceLimits a m
  anova : AnovaLevels (a.q.c : ℝ) m
  residual : ResidualMoments a m l
  extra : B m ext

/-- The full `Replay.Moments` from the chart inputs. -/
theorem moments_of_chart {a : Replay} {m : Fin 64 → ℝ} {l : Fin 25 → ℝ}
    (e : ExteriorTraceLimits a m) (v : AnovaLevels (a.q.c : ℝ) m)
    (r : ResidualMoments a m l) (hc : 0 < (a.q.c : ℝ))
    (hi : a.hi ≠ 0 → m 1 ∈ Set.Icc (a.lo : ℝ) a.hi) : a.Moments m l := by
  obtain ⟨hP, hh⟩ := e.holder hc
  obtain ⟨hk, hk'⟩ := e.kernel r.one hc v.jensen hi
  exact
    { toGramBounds := r.gramBounds
      one := r.one
      H := e.H_nonneg
      h6 := e.h6
      h8 := e.h8
      P := hP
      delta := e.delta hc
      thirdMoment := v.bounds.2.2.2.1
      holderBound := hh
      kernelDiag := hk
      kernelMinor := hk'
      gram := r.gram
      small := r.small
      long := r.long }

namespace ChartState

variable {a : Replay} {p : Mega9OuterParams} {H : ℝ}
  {B : (m : Fin 64 → ℝ) → ExteriorTraceLimits a m → Prop}

/-- Assemble `FinalAssembly.State` from a chart state and the local bound. -/
def toState {B' : (Fin 64 → ℝ) → Prop} (u : ChartState a p H B) (hc : 0 < (a.q.c : ℝ))
    (hi : a.hi ≠ 0 → u.m 1 ∈ Set.Icc (a.lo : ℝ) a.hi) (hB : B' u.m) : State a p H B' :=
  { u.toChartCore with
    moments := moments_of_chart u.ext u.anova u.residual hc hi
    localBound := hB }

end ChartState

end ChartState

/-! ## Consistency of the derived scalar constraints -/

section Consistency

/-- The scalar constraints that `ExteriorTraceLimits` yields unconditionally. -/
def DerivedScalarBounds (c : ℝ) (m : Fin 64 → ℝ) : Prop :=
  0 ≤ m 1 ∧ m 1 ≤ 1 - c ^ 2 ∧ 0 ≤ m 9 ∧ m 55 ≤ m 9 ∧ m 9 ≤ m 1 ∧ 0 ≤ m 8 ∧
    c ^ 2 * m 8 ≤ m 1 ∧ 0 ≤ m 56 ∧ 0 ≤ m 21 ∧ m 21 ^ 3 ≤ (1 - c ^ 2) * m 9 * m 1 * m 56

/-- `ExteriorTraceLimits` implies all of `DerivedScalarBounds`. -/
theorem ExteriorTraceLimits.derivedScalarBounds {a : Replay} {m : Fin 64 → ℝ}
    (e : ExteriorTraceLimits a m) (hc : 0 < (a.q.c : ℝ)) :
    DerivedScalarBounds (a.q.c : ℝ) m :=
  ⟨e.H_nonneg, e.H_le, e.h6, e.h8, e.h6_le_H, e.M₂_nonneg, e.second, e.delta hc, (e.holder hc).1,
    (e.holder hc).2⟩

/-- Non-vacuity: for `0 < c` and every `H ∈ [0, 1 - c²]` (the whole range covered by the three
intervals in `final_059395_minimal_complete`) the ANOVA levels and all derived scalar
constraints hold together at some moment vector with `m 1 = H`.
So the derived constraints do not by themselves exclude any value of `H`; the contradiction
on each interval comes from the certificates. -/
theorem anova_and_derived_consistent {c H : ℝ} (hc : 0 < c)
    (hH : H ∈ Set.Icc (0 : ℝ) (1 - c ^ 2)) :
    ∃ m : Fin 64 → ℝ, m 1 = H ∧ AnovaLevels c m ∧ DerivedScalarBounds c m := by
  let m : Fin 64 → ℝ := fun i =>
    if i = 1 then H else if i = 9 ∨ i = 55 ∨ i = 21 then 0 else (H / c) ^ 2
  have h1 : m 1 = H := rfl
  have h0 (i : Fin 64) (hi : i = 9 ∨ i = 55 ∨ i = 21) : m i = 0 := by
    have : i ≠ 1 := by rcases hi with rfl | rfl | rfl <;> decide
    simp only [m, this, hi, ite_false, ite_true]
  have hq (i : Fin 64) (h1 : i ≠ 1) (h9 : i ≠ 9) (h55 : i ≠ 55) (h21 : i ≠ 21) :
      m i = (H / c) ^ 2 := by
    simp only [m, h1, h9, h55, h21, or_self, ite_false]
  have h7 := hq 7 (by decide) (by decide) (by decide) (by decide)
  have h8 := hq 8 (by decide) (by decide) (by decide) (by decide)
  have h2 := hq 2 (by decide) (by decide) (by decide) (by decide)
  have h56 := hq 56 (by decide) (by decide) (by decide) (by decide)
  have h9 := h0 9 (Or.inl rfl)
  have h55 := h0 55 (Or.inr (Or.inl rfl))
  have h21 := h0 21 (Or.inr (Or.inr rfl))
  refine ⟨m, h1, ⟨0, 0, 0, 0, le_rfl, le_rfl, le_rfl, le_rfl, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [h7, h1]; ring
  · rw [h8, h1]; ring
  · rw [h2, h1]; ring
  · rw [h56, h1]; ring
  have hsq : c ^ 2 * (H / c) ^ 2 = H ^ 2 := by field_simp
  have hH1 : H ≤ 1 := hH.2.trans (sub_le_self _ (sq_nonneg c))
  refine ⟨hH.1, hH.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [h1, h8, h9, h55, h21, h56, hsq] <;> try positivity
  · exact hH.1
  · nlinarith [hH.1, hH1]
  · simp

end Consistency

/-! ## The three intervals -/

section Intervals

theorem low_c : (low.q.c : ℝ) = 59395 / 100000 := by norm_num [low, finalLowScalars]

theorem mid_c : (mid.q.c : ℝ) = 59395 / 100000 := by norm_num [mid, finalMidScalars]

theorem high_c : (high.q.c : ℝ) = 59380 / 100000 := by norm_num [high, finalHighScalars]

theorem low_lo : (low.lo : ℝ) = 0 := by norm_num [low]

theorem low_hi : (low.hi : ℝ) = 161 / 100000 := by norm_num [low]

theorem mid_lo : (mid.lo : ℝ) = 161 / 100000 := by norm_num [mid]

theorem mid_hi : (mid.hi : ℝ) = 6 / 1000 := by norm_num [mid]

theorem high_hi : high.hi = 0 := by norm_num [high]

variable {H : ℝ}

/-- `LowBounds` from the chart inputs: `first` from the ANOVA levels, `second` from the
`BB` limit, `jensen` from the two conditional Jensen traces, and the rest residual. -/
theorem lowBounds_of_chart {m : Fin 64 → ℝ} (e : ExteriorTraceLimits low m)
    (v : AnovaLevels (low.q.c : ℝ) m) (r : LowResidual low m e) : LowBounds m where
  cross := r.cross
  jensen := e.jensen r.hY r.hT
  first := v.bounds.2.1
  second := by
    have h := e.second_div (by rw [low_c]; norm_num)
    rwa [low_c] at h
  square := r.square
  fourth := r.fourth

/-- The first-interval `State` from a chart state. -/
def ChartState.toLowState (u : ChartState low finalLow H (LowResidual low))
    (hH : H ∈ Set.Icc 0 (161 / 100000)) : State low finalLow H LowBounds :=
  u.toState (by rw [low_c]; norm_num)
    (fun _ => by rw [low_lo, low_hi, u.atH]; exact hH)
    (lowBounds_of_chart u.ext u.anova u.extra)

/-- The middle-interval `State` from a chart state; `MiddleBound` comes from the ANOVA
levels and the secant. -/
def ChartState.toMidState (u : ChartState mid finalMid H (NoResidual mid))
    (hH : H ∈ Set.Icc (161 / 100000) (6 / 1000)) : State mid finalMid H MiddleBound :=
  u.toState (by rw [mid_c]; norm_num)
    (fun _ => by rw [mid_lo, mid_hi, u.atH]; exact hH)
    (by
      have hv := u.anova
      rw [mid_c] at hv
      exact hv.middleBound (by rw [u.atH]; exact hH))

/-- The high-interval `State` from a chart state; `M₁ ≤ M₂` comes from the ANOVA levels. -/
def ChartState.toHighState (u : ChartState high finalHigh H (NoResidual high)) :
    State high finalHigh H (fun m => m 7 ≤ m 8) :=
  u.toState (by rw [high_c]; norm_num) (fun h => absurd high_hi h) u.anova.bounds.2.2.1

end Intervals

/-! ## Unconditional facts about limiting clique laws -/

section LimitingLaw

/-- Every limiting clique law has nonnegative fourth-moment excess `H`. -/
theorem LimitingCliqueLaw.H_nonneg {c H : ℝ} (h : LimitingCliqueLaw c H) : 0 ≤ H := by
  obtain ⟨seq, ν, _, hratio, hν, hH⟩ := h.exists_seq
  have hlaw := FreeProb.FiveFaceCliqueBridge.limit_cliqueFaceLaw_fourthMoment_of_weak_tendsto
    seq hν h.pos hratio
  have hmean : c ≤ ∫ v, v 0 ∂(ν : Measure (Fin 5 → ℝ)) := by
    have hm := hlaw.mean
    have hmap : ∫ x, x ∂((ν : Measure (Fin 5 → ℝ)).map (fun v => v 0)) =
        ∫ v, v 0 ∂(ν : Measure (Fin 5 → ℝ)) :=
      integral_map (measurable_pi_apply 0).aemeasurable continuous_id.aestronglyMeasurable
    rwa [hmap] at hm
  rw [hH]
  exact mul_nonneg h.pos.le (sub_nonneg.mpr hmean)

end LimitingLaw

/-! ## The streamlined input and Theorem 1.1 -/

section MainBridge

/-- The finite-field chart-moment input for the `0.59395` bound.
On each interval it asks for a `ChartState`: the measures, chart and signed and tree source
estimate of `FinalAssembly.State`, one family of cliques whose exterior traces converge to the
slots of `m`, the ANOVA levels of the quartet law, and the residual moments.
Every other field of `Replay.Moments`, `LowBounds`, `MiddleBound` and the high bound is derived
in this file. -/
structure FinalChartMomentInput : Prop where
  low : ∀ {H : ℝ}, LimitingCliqueLaw (11879 / 20000) H →
    H ∈ Set.Icc 0 (161 / 100000) →
    Nonempty (ChartState FinalAssembly.low finalLow H (LowResidual FinalAssembly.low))
  mid : ∀ {H : ℝ}, LimitingCliqueLaw (11879 / 20000) H →
    H ∈ Set.Icc (161 / 100000) (6 / 1000) →
    Nonempty (ChartState FinalAssembly.mid finalMid H (NoResidual FinalAssembly.mid))
  high : ∀ {Hr : ℝ}, LimitingCliqueLaw (2969 / 5000) Hr →
    6 / 1000 ≤ Hr →
    Nonempty (ChartState FinalAssembly.high finalHigh Hr
      (NoResidual FinalAssembly.high))

/-- The chart input gives `FinalCliqueRealizationData`. -/
theorem FinalChartMomentInput.toRealizationData (h : FinalChartMomentInput) :
    FinalCliqueRealizationData where
  low hlim hH := (h.low hlim hH).map fun u => u.toLowState hH
  mid hlim hH := (h.mid hlim hH).map fun u => u.toMidState hH
  high hlim hH := (h.high hlim hH).map fun u => u.toHighState

/-- `paleyCliqueConst < 0.59395` from the chart input. -/
theorem cliqueBound_c59395_of_chartInput (h : FinalChartMomentInput) :
    paleyCliqueConst < ((59395 / 100000 : ℝ) : EReal) :=
  cliqueBound_c59395_decimal_of_realizationData h.toRealizationData

/-- The exact frozen statement of Theorem 1.1 (`Paley.main`) from the chart input. -/
theorem main_of_chartInput (h : FinalChartMomentInput) :
    ∃ P₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1), P₀ ≤ p →
      let G := paleyGraph (ZMod p) (by simpa [ZMod.card] using hp4)
      G.indepNum = G.cliqueNum ∧
        (G.cliqueNum : ℝ) ≤ (11879 : ℝ) / 20000 * Real.sqrt (p : ℝ) :=
  main_of_realizationData h.toRealizationData

/-- The seventeen coarser bounds of Table 1, Rows 6–22, from the chart input. -/
theorem table1_cascade_of_chartInput (h : FinalChartMomentInput) :
    paleyCliqueConst < ((59455 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((59525 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((59650 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((59760 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((59795 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((5989 / 10000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((5996 / 10000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((6055 / 10000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((6100 / 10000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((6148 / 10000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((5 / 8 : ℝ) : EReal) ∧
    paleyCliqueConst < ((63299 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((64180 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((65785 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((66195 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((66605 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((68030 / 100000 : ℝ) : EReal) :=
  table1_cascade_of_realizationData h.toRealizationData

/-- Row 12 (`5 / 8`) from the chart input, through the Table 1 cascade. -/
theorem row12_of_chartInput (h : FinalChartMomentInput) :
    paleyCliqueConst < ((5 / 8 : ℝ) : EReal) :=
  (table1_cascade_of_chartInput h).2.2.2.2.2.2.2.2.2.2.1

/-- Row 12 (`5 / 8`) by either route: the chart input, or the two-copy quartet and energy
limits of `FreeProb.TwoCopiesRowLimitBridge` at ratio `5 / 8`. -/
theorem row12_of_chartInput_or_twoCopies
    (h : FinalChartMomentInput ∨
      ∀ seq : FreeProb.FiveFaceCliqueBridge.PrimeCliqueSeq,
        StrictMono seq.p →
        Tendsto seq.p atTop atTop →
        Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop (𝓝 (5 / 8)) →
        Tendsto (fun k =>
          have : Fact (seq.p k).Prime := seq.prime k
          max (quartetMeanSq (seq.S k) - 4) 0) atTop (𝓝 0) ∧
        Tendsto (fun k =>
          have : Fact (seq.p k).Prime := seq.prime k
          max (FreeProb.TwoCopiesRowLimitBridge.finiteInteriorEnergy (seq.S k) +
            FreeProb.TwoCopiesRowLimitBridge.finiteExteriorEnergy (seq.S k)) 0)
            atTop (𝓝 0)) :
    paleyCliqueConst < ((5 / 8 : ℝ) : EReal) := by
  rcases h with h | h
  · exact row12_of_chartInput h
  · exact FreeProb.TwoCopiesRowLimitBridge.paleyCliqueConst_lt_fiveEighths_of_quartet_and_energy h

end MainBridge

end Paley.Higher.FinalCliqueChartBridge

end
