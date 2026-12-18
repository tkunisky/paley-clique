/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.SixAxisCompression
import all Paley.FreeProb.Rows7To12FromOpenWordCascade
import all Paley.Arithmetic.Toolkit.AdmissiblePaths
import all Paley.Tree.FreeProductRealization
import all Paley.Tree.FreeProductProjection
import all Paley.Tree.CliqueStateFaces
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import all Paley.FreeProb.Rows7To12ModelComparisons
import all Paley.FreeProb.Rows7To12UnconditionalComparison
import all Paley.Higher.SignedLineMoments
import all Paley.Arithmetic.Row5MellinCommutationCollapse
import Mathlib.Tactic

/-!
Moments of the average of a Mellin pair against a linear functional.
The only condition on the functional is annihilation of every nonconstant coordinate.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.FourAxis

open Paley.Arithmetic AppendixAAdmissible AppendixAL2
open MellinByConference.Curve.Convolution.Vertex
open MellinBlocks.Radial (Token Script project extent)
open Paley.FreeProb Row5PunctureAndRuleCombinatorics Row5DetAndAltOpenPaths Row5SineDiagonalization
open AmalgamatedCentering Row10AndRow7OpenWordBridge ChartToOpenPathComparison
open Rows6And8And10ChartBridge QuartetFreeMoments
open Rows9And11And12OutlierSectorBridge CliqueFrameArithmeticBridge
open Paley.Tree Paley.Quartet Filter Topology Matrix
open scoped RealInnerProductSpace Matrix
open AppendixACofactor MonodromyRecord Row5PureCovariantMarginalClosure
open Row5DetRuleAndCenterComplete
open scoped Matrix.Norms.Elementwise
open Row5MellinCommutationCollapsePush
open SignedLines (visits check_visits)

noncomputable section

attribute [local instance] instPrime
open UniformSpace

variable (ho : Rate)

variable (Z : ℕ → ℕ → Op ho)
  (hz : ∀ p r : Pair, Z p.1 p.2 * Z r.1 r.2 = ∑ i ∈ degrees p r, Z i.1 i.2)

def pairAverage : Op ho := (1 / 2 : ℝ) • (Z 1 0 + Z 0 1)

include hz

private theorem up_first (a b : ℕ) : Z 1 0 * Z a b =
    Z (a+1) b + if a = 0 then 0 else Z (a-1) b := by
  have h := hz (1,0) (a,b)
  change _ = ∑ i ∈ degrees (1,0) (a,b), Z i.1 i.2 at h
  refine h.trans ?_
  cases a with
  | zero =>
    have he : degrees (1,0) (0,b) = {(1,b)} := by simp [degrees, couple]
    rw [he, Finset.sum_singleton]
    simp
  | succ a =>
    have he : degrees (1,0) (a+1,b) = {(a+2,b), (a,b)} := by
      simp [degrees, couple, List.range_succ,
        show 1 + (a+1) = a+2 by omega]
    rw [he, Finset.sum_insert (by simp), Finset.sum_singleton]
    simp

private theorem up_second (a b : ℕ) : Z 0 1 * Z a b =
    Z a (b+1) + if b = 0 then 0 else Z a (b-1) := by
  have h := hz (0,1) (a,b)
  change _ = ∑ i ∈ degrees (0,1) (a,b), Z i.1 i.2 at h
  refine h.trans ?_
  cases b with
  | zero =>
    have he : degrees (0,1) (a,0) = {(a,1)} := by simp [degrees, couple]
    rw [he, Finset.sum_singleton]
    simp
  | succ b =>
    have he : degrees (0,1) (a,b+1) = {(a,b+2), (a,b)} := by
      simp [degrees, couple, List.range_succ,
        show 1 + (b+1) = b+2 by omega]
    rw [he, Finset.sum_insert (by simp), Finset.sum_singleton]
    simp

def pairMoment (n : ℕ) : ℝ := (visits n 0 0 : ℝ) / 2 ^ n

theorem pair_return (hz0 : Z 0 0 = 1) (φ : Op ho →ₗ[ℝ] ℝ)
    (hc : ∀ a b, 0 < a + b → φ (Z a b) = 0) (n : ℕ) :
    φ (pairAverage ho Z ^ n) = pairMoment n * φ 1 := by
  suffices h : ∀ a b, φ (pairAverage ho Z ^ n * Z a b) =
      (visits n a b : ℝ) / 2 ^ n * φ 1 by
    simpa [hz0, pairMoment] using h 0 0
  induction n with
  | zero =>
    intro a b
    rw [pow_zero, one_mul, visits]
    by_cases h : a + b = 0
    · obtain ⟨rfl,rfl⟩ := Nat.add_eq_zero_iff.mp h
      simp [hz0]
    · rw [hc a b (by omega)]
      simp only [h, ite_false, Nat.cast_zero, zero_div, zero_mul]
  | succ n ih =>
    intro a b
    have hs : pairAverage ho Z * Z a b = (1 / 2 : ℝ) • ((Z 1 0 + Z 0 1) * Z a b) := by
      rw [pairAverage, smul_mul_assoc]
    rw [pow_succ, mul_assoc, hs, add_mul, up_first ho Z hz, up_second ho Z hz,
      mul_smul_comm, visits, pow_succ]
    split_ifs <;> simp only [mul_add, map_smul, map_add, smul_eq_mul, mul_zero, map_zero,
      Nat.cast_add, Nat.cast_zero, ih] <;> ring

end

end Paley.Higher.FourAxis
