/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.Row5MaskedInverseArbitraryClosure
public import Paley.Arithmetic.Row5WitnessConicClosure

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

/-!
# Combined residual for the Mellin-only open words

The even masked triple reduction already excludes the inverse masked pairs.
We make both branches explicit and recover the open-word estimate for use in both rows.
-/

namespace Paley.Arithmetic.Row5CombinedWave60ResidualPush

open Paley.FreeProb Row5FromMellinOnlyOpenWord AppendixAAdmissible MellinOnlyPathClassification
open Row5ExactFrozen Row5ResidualSingleMellin Row5AllSingleUClosed Row5TwoUCollapse
open Row5UnifiedClosureAndResidualPush Row5MellinCommutationCollapsePush
open Row5CycleWitnessAndBalancedCovClosure Row5TwoPermMellinClosurePush
open Row5ArbitraryDegreeMobiusClosurePush Row5MaskedMobiusBlocksClosurePush
open Row5KloostermanHyperbolaClosurePush Row5SalieMaskedHyperbolaClosurePush
open Row5MaskedInverseArbitraryClosurePush Row5ThreeMellinClosurePush Row5WitnessConicClosurePush

def IsPostWave61CombinedResidualMellinOnlyPath (w : OpenPath) : Prop :=
  IsPostWave60IResidualMellinOnlyPath w ∧ IsPostWave61ResidualMellinOnlyPath w

theorem combinedResidual_iff {w : OpenPath} :
    IsPostWave61CombinedResidualMellinOnlyPath w ↔ IsPostWave61ResidualMellinOnlyPath w :=
  ⟨And.right, fun h => ⟨⟨h.1.1, h.2.1⟩, h⟩⟩

theorem maskedInversePath_removed_combined :
    ¬ IsPostWave61CombinedResidualMellinOnlyPath maskedInversePath :=
  fun h => maskedInversePath_removed h.1

theorem threeReflectionWitness_removed_combined :
    ¬ IsPostWave61CombinedResidualMellinOnlyPath threeReflectionWitness :=
  fun h => threeReflectionWitness_removed h.2.1

theorem twoSignPath_removed_combined :
    ¬ IsPostWave61CombinedResidualMellinOnlyPath twoSignPath :=
  fun h => twoSignPath_closed.2.2.2 h.2

theorem postWave59WitnessPath_survives_combined :
    IsPostWave61CombinedResidualMellinOnlyPath postWave59WitnessPath :=
  ⟨postWave59WitnessPath_survives_60I.2.2, postWave61WitnessPath_survives.2.2⟩

private theorem restore {P Q : OpenPath → Prop} (closed : OpenWordCancellationOn Q)
    (rest : OpenWordCancellationOn fun w => P w ∧ ¬ Q w) : OpenWordCancellationOn P :=
  (openWordCancellationOn_or closed rest).mono fun w hw =>
    (em (Q w)).imp_right fun hn => ⟨hw, hn⟩

theorem openWordCancellationOn_mellinOnly_of_combinedResidual
    (hmarg : Mellin.MellinMarginalStmt)
    (hres : OpenWordCancellationOn IsPostWave61CombinedResidualMellinOnlyPath) :
    MellinOnlyOpenWordCancellationStmt := by
  apply mellinOnlyOpenWordCancellationStmt_of_marginal_and_residual hmarg
  apply openWordCancellationOn_residual_of_ultra
  apply openWordCancellationOn_ultra_of_postSingleU
  apply openWordCancellationOn_postSingleU_of_postTwoU
  apply openWordCancellationOn_postTwoU_of_postWave55 hmarg
  apply restore (openWordCancellationOn_mellinMerge hmarg)
  have h57 : OpenWordCancellationOn IsPostWave57ResidualMellinOnlyPath := by
    apply restore openWordCancellationOn_balancedTwoPermMellinCut
    apply restore (openWordCancellationOn_arbitraryDegreeMobiusCut hmarg)
    apply restore openWordCancellationOn_maskedMobiusCut
    apply restore openWordCancellationOn_allTwoPermArbitraryConvCut
    apply restore openWordCancellationOn_maskedArbitraryConvTwoPermCut
    apply restore openWordCancellationOn_threeReflection
    apply restore openWordCancellationOn_allMaskedTwoPermCut
    apply restore openWordCancellationOn_evenMaskedTriple
    exact hres.mono fun _ h => combinedResidual_iff.mpr ⟨h.1.1, h.1.2, h.2⟩
  apply restore openWordCancellationOn_balancedCycleCut
  apply restore (openWordCancellationOn_fullMellinMerge hmarg)
  exact h57.mono fun _ h => ⟨h.1.1, h.1.2, h.2⟩

theorem cliqueBound_c68634297_of_marginal_and_combinedResidual
    (hmarg : Mellin.MellinMarginalStmt)
    (hres : OpenWordCancellationOn IsPostWave61CombinedResidualMellinOnlyPath) :
    paleyCliqueConst ≤ ((Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) : ℝ) : EReal) ∧
      Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) < (68634297 / 100000000 : ℝ) :=
  cliqueBound_c68634297_of_mellinOnly_openWord
    (openWordCancellationOn_mellinOnly_of_combinedResidual hmarg hres)

theorem row6_of_marginal_modelEdge_and_combinedResidual
    (hmarg : Mellin.MellinMarginalStmt)
    (hedge : Row6AmalgArithmeticBridge.Row6ModelEdgeStmt)
    (hres : OpenWordCancellationOn IsPostWave61CombinedResidualMellinOnlyPath) :
    paleyCliqueConst < ((68030 / 100000 : ℝ) : EReal) :=
  paleyCliqueConst_lt_68030_of_mellinOnly_openWord_and_modelEdge
    (openWordCancellationOn_mellinOnly_of_combinedResidual hmarg hres) hedge

section IdentityBlocks

open Row5PunctureAndRuleCombinatorics Row5RuleAndCenterClosing

variable (K : Type) [Field K] [Fintype K] [DecidableEq K]

local notation "R" => permTorusMat K permRr
local notation "E" => unitPunct K

/-- The torus reflection loses the point one. Even so, two identity blocks give
a trace only one below the dimension, so unrestricted inverse pairs cannot cancel. -/
theorem trace_identityBlocks_permRr :
    (1 * R * 1 * R).trace = (Fintype.card K : ℝ) - 2 := by
  have hr : R * R = 1 - E := permR_mul_permR
  have he : Matrix.trace E = 1 := by
    simp [Matrix.trace, Matrix.diag_apply, unitPunct, Matrix.vecMulVec_apply]
  rw [one_mul, mul_one, hr, Matrix.trace_sub, he, Matrix.trace_one, Fintype.card_units,
    Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  ring

/-- The normalized trace stays bounded away from zero as the field grows. -/
theorem normalizedTrace_identityBlocks_permRr (hq : 3 ≤ Fintype.card K) :
    (1 : ℝ) / 2 ≤ (1 * R * 1 * R).trace / (Fintype.card Kˣ : ℝ) := by
  rw [trace_identityBlocks_permRr, le_div_iff₀ (by positivity), Fintype.card_units,
    Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  linarith [show (3 : ℝ) ≤ Fintype.card K by exact_mod_cast hq]

/-- Complete the reflection to a permutation of the units by fixing one. -/
theorem trace_identityBlocks_completedReflection :
    (1 * (R + E) * 1 * (R + E)).trace = (Fintype.card Kˣ : ℝ) := by
  have hr : R * R = 1 - E := permR_mul_permR
  have h (x y : Kˣ) : R x y = if (x : K) = 1 - (y : K) then 1 else 0 :=
    permTorusMat_permR_apply x y
  have re : R * E = 0 := by
    ext x y
    simp [Matrix.mul_apply, unitPunct, Matrix.vecMulVec_apply, h, mul_ite, x.ne_zero]
  have er : E * R = 0 := by
    ext x y
    have hy : (1 : K) ≠ 1 - (y : K) := by
      intro he
      exact y.ne_zero (by linear_combination he)
    simp [Matrix.mul_apply, unitPunct, Matrix.vecMulVec_apply, mul_ite]
    simp [h, hy]
  have ee : E * E = E := by
    ext x y
    simp [Matrix.mul_apply, unitPunct, Matrix.vecMulVec_apply, mul_ite]
  rw [one_mul, mul_one, add_mul, mul_add, mul_add, hr, re, er, ee, add_zero, zero_add,
    sub_add_cancel, Matrix.trace_one]

theorem trace_identityBlocks_completedReflection_eq_card_sub_one :
    (1 * (R + E) * 1 * (R + E)).trace = (Fintype.card K : ℝ) - 1 := by
  rw [trace_identityBlocks_completedReflection, Fintype.card_units,
    Nat.cast_sub Fintype.card_pos, Nat.cast_one]

theorem normalizedTrace_identityBlocks_completedReflection :
    (1 * (R + E) * 1 * (R + E)).trace / (Fintype.card Kˣ : ℝ) = 1 := by
  rw [trace_identityBlocks_completedReflection, div_self (by positivity)]

end IdentityBlocks

end Paley.Arithmetic.Row5CombinedWave60ResidualPush
