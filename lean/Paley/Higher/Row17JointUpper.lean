/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.ExchangeAlternatingMode
public import Paley.Higher.QuarticChartLink
public import Paley.Higher.VertexUpper
import Mathlib.Tactic

/-!
A joint upper bound on prime clique sequences
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.ExchangeTree

open Paley.FreeProb Paley.Quartet Paley.Spectral Paley.Tree
open CliqueFrameArithmeticBridge Row12TwoCopyOperatorBridge Row12FromOpenWordBridge
open Row12AndRows911BulkMomentsPush FiveFaceCliqueBridge
open Paley.Arithmetic Row5SineDiagonalization ChartToOpenPathComparison
open Filter Topology Matrix Finset
open scoped BigOperators

noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
variable {S : Finset (Option K)} {T : Option K × Option K × Option K}

open Row12IndependentMarkBridge Row12SpectralTailAndAnchorBridge AppendixAAdmissible

local notation "C" => projConfR K
local notation "U" => projU K

variable (hq : Fintype.card K % 4 = 1)
variable (hc : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → projConfR K x y = 1)
variable (ht : T ∈ orderedTriples S)

open TwoCopiesRowLimitBridge Row12DistinctTripleRepair

local notation "yq" => ((1 : ℝ) / Real.sqrt (Fintype.card K : ℝ))

open SignedLines

open PairCert.Row17 Rows7To12ModelComparisonsPush

open Rows9And11And12OutlierSectorBridge

open WideCert.Row17

open ResidualTree (field4 fieldAlt third near_form end_form four_link alt_link)
open scoped RealInnerProductSpace

def plain : Family := fun p =>
  θ17 • fieldCubic p + j17 • field4 (fun a _ => a) p + l17 • field4 third p +
    (-(c17*j17+q17)) • fieldAlt p

def extra : Family := fun p => plain p + matrix bill p

variable (ho : Rows6To23.OpenWordCancellationStmt)

theorem plain_link :
    Link ho plain (fun x => principal ho (chart ho x) (chart ho x) -
      (c17*j17+q17) * alternatingThree ho (chart ho x) (chart ho x)) := by
  simp_rw [principal, sub_eq_add_neg, ← neg_mul, near_form ho _ ((chart_projection ho).idem _),
    end_form ho _ ((chart_projection ho).idem _)]
  exact ((((cubic_link ho).scale θ17).add ((four_link ho (fun a _ => a)).scale j17)).add
    ((four_link ho third).scale l17)).add ((alt_link ho).scale _)

theorem linked_upper (x : Space ho) :
    ⟪x,vertex.chartTest ho x⟫ +
      ((principal ho (chart ho x) (chart ho x) -
        (c17*j17+q17) * alternatingThree ho (chart ho x) (chart ho x)) +
        (∑ a, readAt (inspect ho x a) bill) / 6) ≤ 0 := by
  have h := chart_upper ho x
  change ⟪x, vertex.chartTest ho x⟫ +
      (contrast ho (chart ho x) (aug ho x 1) +
        (∑ a, WideCert.adjustment ho a c17 γ17 σ₀ σ₁ (aug ho x)
          (lineMean ho a (chart ho x))) / 6 +
        (∑ a, spec.price ho 7 a (aug ho x)) / 6) ≤ 0 at h
  rw [contrast, alt_symm ho (chart ho x) (aug ho x 1)] at h
  simp only [bill, map_add, read_price, sum_add_distrib, add_div, read_corrections]
  linarith only [h]

def evaluated (seq : PrimeCliqueSeq) (k : ℕ) :=
  have : Fact (seq.p k).Prime := seq.prime k
  vertex.energyMean (seq.S k) + testValue seq extra k

include ho in
theorem joint_upper (seq : PrimeCliqueSeq) (hp : Tendsto seq.p atTop atTop)
    (hr : Tendsto (fun i => ((seq.S i).card : ℝ) / Real.sqrt (seq.p i : ℝ)) atTop (𝓝 c17)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, evaluated seq k ≤ ε := by
  have : ∀ k, Fact (seq.p k).Prime := seq.prime
  obtain ⟨hs,L,hL,he⟩ := (plain_link ho).add (tests_link ho bill)
  have hf := combo_upper ho 1 vertex.terms hL hs
    (fun x => by rw [he]; exact linked_upper ho x) seq plan.positive hp hr
  have hd := (errorSize_limit.comp
    (tendsto_natCast_atTop_atTop.comp hp)).const_mul vertex.correctionFactor
  rw [mul_zero] at hd
  intro ε hε
  filter_upwards [hf _ (half_pos hε), hd.eventually (ge_mem_nhds (half_pos hε))] with k hk he'
  have hq := card_zmod_mod_four _ (seq.mod_four k)
  have herr := vertex.state_correction plan.bounded hq (seq.clique k) (seq.card_ge_five k)
  rw [ZMod.card] at herr
  simp only [testValue, map_add, vertex.state_combo hq, zero_add] at hk
  simp only [Function.comp_apply] at he'
  simp only [evaluated, extra, testValue, map_add]
  linarith only [herr, hk, he']

end

end Paley.Higher.ExchangeTree
