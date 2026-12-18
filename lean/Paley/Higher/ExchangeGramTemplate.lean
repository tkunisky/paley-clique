/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.ExchangeInitialGram

import Mathlib.Tactic

/-!
The twenty nonconstant moments of the exchange test

The order agrees with the verification certificate after the leading constant.
The residual comes first in the enlarged block. The selection map restores
the order in the completed square, including the duplicated column.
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
variable {S : Finset (Option K)}

open Row12IndependentMarkBridge Row12SpectralTailAndAnchorBridge AppendixAAdmissible

local notation "C" => projConfR K
local notation "U" => projU K

variable (hq : Fintype.card K % 4 = 1)
variable (hc : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → projConfR K x y = 1)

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

structure Data where
  H : ℝ
  M3 : ℝ
  Z : ℝ
  R : ℝ
  J : ℝ
  L : ℝ
  M1 : ℝ
  M2 : ℝ
  H6 : ℝ
  Z0 : ℝ
  T0 : ℝ
  J0 : ℝ
  L0 : ℝ
  w33 : ℝ
  w34 : ℝ
  w44 : ℝ
  l33 : ℝ
  l34 : ℝ
  l44 : ℝ
  rr : ℝ

namespace Data

variable (p : Data) (b r : ℝ)

def A := initial b p.H p.R p.H p.Z (b * p.H + p.Z) p.J p.L -
  inGram b r p.H p.M2

def D := initial b p.H p.R p.H6 p.Z0 p.T0 p.J0 p.L0 -
  inGram b r p.H p.M1

def T := border (p.A b r) (p.D b r) p.w33 p.w34 p.w44

def Q := border (p.A b r) (p.A b r) p.l33 p.l34 p.l44

def E := (1/4 : ℝ) • (p.A b r + p.D b r + p.T b r + p.Q b r)

def cross := crossRow b (p.T b r) (p.D b r)

def extended := attachRow p.rr (p.cross b r) (p.E b r)

def combined := attachRow p.M3 (Fin.cons 0 (tag b r p.H p.M2))
  (attachRow p.rr (p.cross b r) (p.E b r + inGram b r p.H ((p.M2 + p.M1) / 2)))

def mass := (p.combined b r).submatrix select select

def moment := !![1, p.H / r; p.H / r, p.M1]

def cash : Fin 5 → ℝ :=
  ![p.M3 - 2 * p.M2 + p.M1, p.M2 - p.M1, p.H6 - r^2 * p.M1, p.H - p.H6, p.H/2 - p.rr]

def credit (i : Fin 5) := (ExchangeDual.prizes i : ℝ) * p.cash r i

def prize := p.credit r 0 + p.credit r 1 + p.credit r 2 + p.credit r 3 + p.credit r 4

def restrict {m k : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) (f : Fin k → Fin m) :=
  B.submatrix f f

def mean := restrict (p.D b r) ![1,2,3,4]
def variation := restrict (p.A b r - p.D b r) ![2,3,4]
def plus := restrict (p.A b r + p.D b r - p.T b r - p.Q b r) ![1,3,4]
def minus := restrict (p.A b r - p.D b r + p.T b r - p.Q b r) ![3,4]
def odd := restrict (p.A b r - p.D b r - p.T b r + p.Q b r) ![2,3,4]
def twist := restrict (p.Q b r) ![1,3,4]
def rest := restrict (p.A b r - p.Q b r) ![1,3,4]
def enlarged := restrict (p.extended b r) ![2,3,4,5,0]

def weighted := pairTrace ExchangeDual.mass (p.mass b r) +
    pairTrace ExchangeDual.mean (p.mean b r) +
    pairTrace ExchangeDual.variation (p.variation b r) +
    pairTrace ExchangeDual.plus (p.plus b r) +
    pairTrace ExchangeDual.minus (p.minus b r) +
    pairTrace ExchangeDual.odd (p.odd b r) +
    pairTrace ExchangeDual.twist (p.twist b r) +
    pairTrace ExchangeDual.remainder (p.rest b r) +
    pairTrace ExchangeDual.extended (p.enlarged b r) +
    pairTrace ExchangeDual.moment (p.moment r) + p.prize r

def target := (chargeA : ℝ) + (chargeB : ℝ) * p.H + (chargeC : ℝ) * p.M3 +
  (chargeZ : ℝ) * p.Z - q17 * p.R + j17 * p.J + l17 * p.L -
  α17 * c17 * p.M2 + (α17 + total17 / 4) * c17 * p.H6

end Data

def observedData (S : Finset (Option K)) : Data :=
  ⟨fourthBias S, TwoCopies.second S, Z S, altMean S, Jm S, fourMean S third, M₁ S, M₂ S,
    H₆ S, Vfull S 3 2, Vfull S 4 2, Vfull S 4 3, Vfull S 4 4,
    Tex S 3 3, Tex S 3 4, Tex S 4 4, Lex S 3 3, Lex S 3 4, Lex S 4 4, rr S⟩

end

end Paley.Higher.ExchangeTree
