/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.ExchangeGramTemplate

import Mathlib.Tactic

/-!
Realizing all of the template matrices on the same clique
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

open ResidualTree
open Row5FiniteFieldChart

variable {i j k : Option K}
variable (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S)

local notation "n" => (S.card : ℝ)
local notation "bS" => cliqueVec S
local notation "ws" => (U *ᵥ cliqueVec S)

local notation "pS" => observedData S
local notation "cp" => cliqueCp S
local notation "rS" => TwoCopies.scale S

include hq hc

theorem observed_A (hs : S.Nonempty) : (pS).A cp rS = Aex S := by
  rw [Aex_eq hq hc hs, gram_full hq hc hs]
  rfl

theorem observed_D (hs : S.Nonempty) : (pS).D cp rS = Dex S := by
  rw [Dex_eq hq hc hs, avg_full hq hc hs]
  rfl

theorem observed_T (hs : S.Nonempty) : (pS).T cp rS = Tex S := by
  rw [Data.T, observed_A hq hc hs, observed_D hq hc hs]
  exact (Tex_eq hq S).symm

theorem observed_Q (hs : S.Nonempty) : (pS).Q cp rS = Lex S := by
  rw [Data.Q, observed_A hq hc hs]
  exact (Lex_eq hq hs).symm

theorem observed_E (hs : S.Nonempty) : (pS).E cp rS = Eex S := by
  rw [Data.E, observed_A hq hc hs, observed_D hq hc hs, observed_T hq hc hs,
    observed_Q hq hc hs, Eex_eq hq hs]

theorem observed_extended (hs : S.Nonempty) : (pS).extended cp rS = bigger S := by
  rw [Data.extended, Data.cross, observed_E hq hc hs, observed_T hq hc hs, observed_D hq hc hs]
  rfl

theorem observed_mass (hs : S.Nonempty) :
    pairTrace ExchangeDual.mass ((pS).mass cp rS) = expense S := by
  rw [Data.mass, Data.combined, Data.cross, observed_E hq hc hs, observed_T hq hc hs,
    observed_D hq hc hs, expense_eq hq hc hs]
  rfl

theorem observed_moment (hs : S.Nonempty) : Positive ((pS).moment rS) := by
  let v (x : Option K) : Fin 2 → Unit → ℝ := ![fun _ => 1, fun _ => one S x]
  have he : (pS).moment rS =
      Matrix.of fun a d => 𝔼 x ∈ S, along univ (v x a) (v x d) := by
    ext a d
    fin_cases a <;> fin_cases d <;>
      simp [Data.moment, observedData, along, v, expect_const hs, first_one, first_eq hq hc hs,
        M₁, sq]
  rw [he]
  exact pos_avg S (fun x => Matrix.of fun a d => along univ (v x a) (v x d))
    fun x _ => pos_gram univ (v x)

theorem observed_matrices (hs : S.Nonempty) :
    expense S + (pS).prize rS ≤ (pS).weighted cp rS := by
  rw [Data.weighted, observed_mass hq hc hs, Data.mean, Data.variation, Data.plus, Data.minus,
    Data.odd, Data.twist, Data.rest, Data.enlarged, observed_extended hq hc hs,
    observed_A hq hc hs, observed_D hq hc hs, observed_T hq hc hs, observed_Q hq hc hs]
  refine add_le_add_left ?_ _
  refine le_add_of_le_of_nonneg ?_ ((observed_moment hq hc hs).full ExchangeDual.moment_posDef)
  refine le_add_of_le_of_nonneg ?_ ((positive_bigger hq S).pay ExchangeDual.extended_posDef _)
  refine le_add_of_le_of_nonneg ?_ ((positive_AL hq hs).pay ExchangeDual.remainder_posDef _)
  refine le_add_of_le_of_nonneg ?_ ((positive_L S).pay ExchangeDual.twist_posDef _)
  refine le_add_of_le_of_nonneg ?_ ((positive_odd hq hs).pay ExchangeDual.odd_posDef _)
  refine le_add_of_le_of_nonneg ?_ ((positive_minus hq hs).pay ExchangeDual.minus_posDef _)
  refine le_add_of_le_of_nonneg ?_ ((positive_plus hq hs).pay ExchangeDual.plus_posDef _)
  refine le_add_of_le_of_nonneg ?_ ((positive_AD hq hs).pay ExchangeDual.variation_posDef _)
  exact le_add_of_nonneg_right ((positive_D S).pay ExchangeDual.mean_posDef _)

end

end Paley.Higher.ExchangeTree
